"""Check the explicit gap constants and find a rational law below the endpoint."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import comb
from pathlib import Path

from three_copy_fine_budget import N, model
from three_copy_high_trivial import LinearUpper, recover, search, violation_report
from three_copy_swap_compression import augment, identities
from three_copy_tripartition_energy import add_tripartition, incumbent_model, inferred_energies

CAP = Fraction(1, 3**11)
NECESSARY_GAP = Fraction(1, 10**40)
TRIAL_GAP = CAP / 1024


def arithmetic():
    """Replay the rational comparisons behind the conservative constants."""
    delta = Fraction(1, 10**30)
    sqrt_delta = Fraction(1, 10**15)
    transfer = 2 * 10**5
    diagonal = 10**7
    constraint = 4 * 10**8
    local_commutator = 400
    rounded = 2 * 10**14
    errors = {
        "delta": delta,
        "eta": diagonal * sqrt_delta,
        "epsilon": constraint * sqrt_delta,
        "mu": local_commutator * constraint * sqrt_delta,
        "xi": rounded * sqrt_delta,
    }
    eta, mu, xi = (errors[name] for name in ("eta", "mu", "xi"))
    fixed_overlap = 1 - Fraction(11, 3) * xi**2
    checks = {
        "average_to_labeled": N * comb(N - 1, 5) * 3**12 * NECESSARY_GAP < delta,
        "spectral_rank": 2 * delta < 1,
        "rank_one_overlap": Fraction(1, 4) <= Fraction(23, 75) <= Fraction(9, 25) <= Fraction(4, 9),
        "eigenvalue_gap": Fraction(1, 3) - Fraction(8, 100) > Fraction(1, 100),
        "polynomial_transfer": 2 * (8 * 10**4)**2 <= transfer**2,
        "dephasing": 36 * transfer <= diagonal,
        "exact_fibers": 3 * eta < Fraction(1, 243),
        "product_constraint": 1458 * diagonal**2 <= constraint**2,
        "global_to_local_commutator": 16 * 3**5 < 64**2 and 384 <= local_commutator,
        "nonzero_rounded_scalar": 18 * mu < 1,
        "support_preserved": (150 * mu)**2 < 3,
        "rounded_product": (1 + 6 * 150 * local_commutator) * constraint <= rounded,
        "commutation_discrete": (4 * xi)**2 < 3,
        "fixed_projector": fixed_overlap > Fraction(1, 3),
        "phase_consistency": 3 * fixed_overlap > xi**2,
        "trial_implies_proven_cut": TRIAL_GAP > NECESSARY_GAP,
    }
    if not all(checks.values()):
        raise ValueError("A quantitative comparison in the proof failed")
    return {"comparisons": len(checks), "maximum_errors": {k: str(v) for k, v in errors.items()},
            "fixed_projector_overlap_lower": str(fixed_overlap)}


def model_with_gap(data):
    rows, column = add_tripartition(*incumbent_model(data))
    order = 10
    offset = Fraction(12524, 19683)
    scale = Fraction(comb(N, order), 6**order)
    source = {i: 2**row.ss for i, row in enumerate(rows)
              if not isinstance(row, LinearUpper) and row.swap_shape is None and row.ss + row.aa == order}
    if len(source) != 11:
        raise ValueError("Missing order-ten moments")
    added = [LinearUpper(category, (order,), (offset + 252 * (CAP - gap)) * scale)
             for category, gap in (("proven_gap", NECESSARY_GAP), ("trial_gap", TRIAL_GAP))]

    def new_column(count):
        total = 0
        for i, value in column(count):
            yield i, value
            total += source.get(i, 0) * value
        if total:
            yield len(rows), total
            yield len(rows) + 1, total

    return rows + added, new_column


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("archive", type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=float, default=155)
    if (args := parser.parse_args()).seconds <= 0:
        parser.error("--seconds must be positive")

    report = arithmetic()
    data = augment(model(args.witness))
    rows, column = model_with_gap(data)
    previous = json.loads(args.archive.read_text())["certificate"]
    _, values = recover(previous, data, rows, column)
    if violation_report(rows, values)["total"] != 2:
        raise ValueError("The archive should violate precisely the two gap boundaries")
    summary = {
        "witness_sha256": sha256(args.witness.read_bytes()).hexdigest(),
        "archived_law_sha256": sha256(args.archive.read_bytes()).hexdigest(),
        "proven_gap": str(NECESSARY_GAP),
        "trial_gap": str(TRIAL_GAP),
        "arithmetic_replay": report,
    }

    def exact_energy(certificate):
        weights, values = recover(certificate, data, rows, column)
        checks = identities(weights)
        if (violation_report(rows, values)["total"] or checks["forbidden_cells_with_positive_mass"]
                or checks["antipodal_equalities_violated"]):
            raise ValueError("The recovered law violates a cumulative constraint")
        return inferred_energies(rows, values)["1,5,5"]

    if args.verify:
        saved = json.loads(args.verify.read_text())
        if any(saved[key] != value for key, value in summary.items()):
            raise ValueError("The archived arithmetic and input digests did not replay")
        if saved["status"] == "exact_feasible":
            if exact_energy(saved["certificate"]) != saved["trial_energy"]:
                raise ValueError("The recovered trial energy did not replay")
        elif saved["status"] != "inconclusive":
            raise ValueError("Unexpected recorded result")
        print(json.dumps({**summary, "status": saved["status"], "verified": True}, sort_keys=True))
        return

    print(json.dumps(summary, sort_keys=True), flush=True)
    certificate, report = search(data, rows, column, args.seconds, condition_columns=True, solver_tolerance=1e-7)
    saved = {**summary, "status": "inconclusive", **report, "certificate": certificate}
    if certificate is not None:
        saved["trial_energy"] = exact_energy(certificate)
    args.output.write_text(json.dumps(saved, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in saved.items() if k != "certificate"}, sort_keys=True))


if __name__ == "__main__":
    main()
