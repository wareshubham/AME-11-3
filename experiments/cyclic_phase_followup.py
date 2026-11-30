"""Check the best cubic candidate and look for direct quartic Gram witnesses."""

import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

import numpy as np


N = 11
K = 5
Q = 3
N_BASELINES = Q**K
MAX_GENERAL_TESTS = 512


def trits(codes, width):
    return ((np.asarray(codes)[..., None] // (Q ** np.arange(width))) % Q).astype(np.int16)


def translation_representatives():
    masks = []
    mask_limit = (1 << N) - 1
    for sites in combinations(range(N), K):
        mask = sum(1 << i for i in sites)
        rotations = [((mask << i) | (mask >> (N - i))) & mask_limit for i in range(N)]
        if mask == min(rotations):
            masks.append((mask, sites))
    return [sites for _, sites in sorted(masks)]


def phase_exponents(words, quadratic, monomial, coefficient):
    translated = (np.arange(N)[:, None] + np.array(monomial)[None, :]) % N
    quartic_or_cubic = np.prod(words[:, translated], axis=2, dtype=np.int16).sum(axis=1)
    phase = coefficient * quartic_or_cubic
    for distance, weight in enumerate(quadratic, 1):
        if weight:
            neighboring = np.roll(words, -distance, axis=1)
            phase += weight * np.sum(words * neighboring, axis=1)
    return phase % Q


def verify_cubic(archive):
    from evaluator.numerical import evaluate

    summary = json.loads(archive.read_text().splitlines()[-1])
    candidate = summary["best"]
    phase = phase_exponents(
        trits(np.arange(Q**N), N)[:, ::-1],
        candidate["quadratic"],
        candidate["monomial"],
        candidate["coefficient"],
    )
    omega = np.exp(2j * np.pi / Q)
    vector = np.array([1, omega, omega**2])[phase] / np.sqrt(Q**N)
    result = evaluate(vector)
    verify = {
        "max_defect": Fraction(candidate["worst_defect_numerator"], Q ** (N-K)),
        "mean_defect": Fraction(candidate["orbit_sum_defect_numerator"], Q ** (N-K) * summary["cut_orbits"]),
    }
    if result["cut_count"] != 462:
        raise ValueError("Unexpected frozen evaluator cut count")
    expected = {metric: str(value) for metric, value in verify.items()}
    for metric, value in verify.items():
        if not np.isclose(result[metric], float(value), rtol=0, atol=1e-12):
            raise ValueError(f"Frozen evaluator mismatch in {metric}")
    defects = np.array([entry["defect"] for entry in result["cuts"]])
    numerators = np.rint(Q ** (N-K) * defects).astype(int)
    if not np.allclose(defects, numerators / Q ** (N-K), rtol=0, atol=1e-12):
        raise ValueError("At least one cut fails defect integrality at scale 729")
    if np.count_nonzero(numerators == 0) != candidate["ideal_cuts"]:
        raise ValueError("Ideal cut count mismatch")
    result.update({
        "exact_scaled_metrics": expected,
        "exact_raw_purity_excess": {metric: str(value / Q**K) for metric, value in verify.items()},
        "cut_numerator_denominator": Q ** (N-K),
        "frozen_evaluator_sha256": sha256(Path("evaluator/numerical.py").read_bytes()).hexdigest(),
        "candidate": candidate,
    })
    return result


def read_survivors(archive):
    entries = [json.loads(line) for line in archive.read_text().splitlines()]
    keys = [(entry["orbit"], entry["coefficient"]) for entry in entries]
    if set(keys) != {(orbit, coefficient) for orbit in range(80) for coefficient in (1, 2)}:
        raise ValueError("Incomplete quartic checkpoint")
    if len(keys) != len(set(keys)):
        raise ValueError("Duplicate quartic checkpoint entry")
    for entry in entries:
        remaining = entry["unresolved_baseline_codes"]
        if len(set(remaining)) != len(remaining) or not all(0 <= code < N_BASELINES for code in remaining):
            raise ValueError("Invalid survivor list")
        if len(remaining) + entry["direct_rejections"] != N_BASELINES:
            raise ValueError("Wrong quartic checkpoint coverage count")
        for code in remaining:
            yield entry["orbit"], entry["coefficient"], entry["monomial"], code


def reference_kernel(cuts, shifts, quadratic):
    coordinates = np.arange(N)
    distance = (coordinates[:, None] - coordinates[None, :]) % N
    distances = np.minimum(distance, N - distance)
    adjacency = np.r_[0, quadratic][distances]
    for cut_index, (a, b) in enumerate(cuts):
        cross = adjacency[np.ix_(a, b)]
        for shift_index in np.flatnonzero(np.all((shifts @ cross) % Q == 0, axis=1)):
            yield cut_index, int(shift_index)


def witness_counts(a, b, complements, row, shift, quadratic, monomial, coefficient):
    before = np.zeros((Q ** (N-K), N), dtype=np.int16)
    before[:, a] = row
    before[:, b] = complements
    after = before.copy()
    after[:, a] = (row + shift) % Q
    before_phase = phase_exponents(before, quadratic, monomial, coefficient)
    after_phase = phase_exponents(after, quadratic, monomial, coefficient)
    return np.bincount((after_phase - before_phase) % Q, minlength=Q)


def verify_quartics(archive):
    a_cuts = translation_representatives()
    cuts = [(a, tuple(i for i in range(N) if i not in a)) for a in a_cuts]
    row_words = trits(np.arange(Q**K), K)
    shifts = np.array([word for word in row_words[1:] if next(d for d in word if d) == 1])
    complements = trits(np.arange(Q ** (N-K)), N-K)
    if len(cuts) != 42 or len(shifts) != 121:
        raise ValueError("Unexpected row-shift or cut geometry")
    kernels = {}
    witnesses = []
    unresolved = []
    tested = 0
    used_kernel = 0
    for orbit, coefficient, monomial, code in read_survivors(archive):
        quadratic = row_words[code]
        if code not in kernels:
            kernels[code] = list(reference_kernel(cuts, shifts, quadratic))
        target_settings = [(c, d, shifts[d]) for c, d in kernels[code]]
        general_settings = [
            ((17*i) % len(cuts), (37*i + i//42) % len(shifts), row_words[1 + (79*i + i//121) % (Q**K-1)])
            for i in range(MAX_GENERAL_TESTS)
        ]
        for attempt, (cut_index, shift_index, row) in enumerate(target_settings + general_settings):
            a, b = cuts[cut_index]
            shift = shifts[shift_index]
            counts = witness_counts(a, b, complements, row, shift, quadratic, monomial, coefficient)
            tested += 1
            if np.all(counts == counts[0]):
                continue
            first_tactic = attempt < len(target_settings)
            used_kernel += first_tactic
            witnesses.append({
                "orbit": orbit, "coefficient": coefficient, "quadratic_code": code,
                "cut": a, "row": row.tolist(), "shift": shift.tolist(), "root_counts": counts.tolist(),
            })
            break
        else:
            unresolved.append({"orbit": orbit, "coefficient": coefficient, "quadratic_code": code})
    return {"candidates": len(witnesses) + len(unresolved), "total_exact_tests": tested,
            "centered_reference_kernel_witnesses": used_kernel, "rejected": len(witnesses),
            "unresolved": unresolved, "witnesses": witnesses}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("cubic-evaluator", "quartic-survivors"))
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    evaluator_control = args.mode == "cubic-evaluator"
    result = verify_cubic(args.archive) if evaluator_control else verify_quartics(args.archive)
    args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    if evaluator_control:
        print(json.dumps({key: result[key] for key in ("cut_count", "max_defect", "mean_defect",
                                                      "exact_scaled_metrics")}))
    else:
        print(json.dumps({key: result[key] for key in ("candidates", "rejected", "total_exact_tests",
                                                      "centered_reference_kernel_witnesses", "unresolved")}))


if __name__ == "__main__":
    main()
