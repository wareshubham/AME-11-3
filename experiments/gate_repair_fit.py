"""Fit three-qutrit gates with a full-cut Pauli purity objective."""

import argparse
from itertools import combinations, product
import json
from pathlib import Path
import sys

import numpy as np
from scipy.fft import fftn, ifftn
from scipy.linalg import expm

from gate_repair import DAHBI, DAHBI_BAD_CUTS, graph_labels, require

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from evaluator.numerical import evaluate


LOCAL_DIMENSION = 27
LOCAL_LABELS = np.array(list(product(range(9), repeat=3)))
QN = np.array(list(product(range(3), repeat=3)))
PLACES = np.array([9, 3, 1])
WHOLE_LABEL_COUNT = 729
SHIFTS = (LOCAL_LABELS // 3) @ PLACES
PHASES = (LOCAL_LABELS % 3) @ PLACES
PLUS = (QN[:, None, :] + QN[None, :, :]) % 3 @ PLACES
MINUS = (QN[None, :, :] - QN[:, None, :]) % 3 @ PLACES
SHIFT_INDEX = (
    SHIFTS[:, None], SHIFTS[None, :], PHASES[:, None], PHASES[None, :],
)
REVERSE_SHIFT = (
    np.arange(LOCAL_DIMENSION)[:, None, None, None],
    np.arange(LOCAL_DIMENSION)[None, :, None, None],
    MINUS[:, None, :, None],
    MINUS[None, :, None, :],
)
CUTS = list(combinations(range(11), 5))
IDENTITY = np.eye(LOCAL_DIMENSION)
ROOT = np.exp(2j * np.pi / 3)


def transfer(unitary):
    """Fourier-transform over the two basis indices of Ū shifted times U."""
    shifted = unitary[PLUS[:, None, :, None], PLUS[None, :, None, :]]
    correlation = (unitary * shifted.conj()).reshape(27, 27, 3, 3, 3, 3, 3, 3)
    transformed = fftn(ifftn(correlation, axes=(2, 3, 4)), axes=(5, 6, 7))
    return transformed.reshape(27, 27, 27, 27)[SHIFT_INDEX], shifted


def transfer_gradient(unitary, shifted, gradient):
    spectrum = np.empty((27, 27, 27, 27), dtype=complex)
    spectrum[SHIFT_INDEX] = gradient
    correlation = ifftn(fftn(spectrum.reshape(27, 27, 3, 3, 3, 3, 3, 3), axes=(2, 3, 4)),
                        axes=(5, 6, 7)).reshape(27, 27, 27, 27)
    direct = (correlation * shifted).sum(axis=(0, 1))
    through_shift = (correlation.conj() * unitary)[REVERSE_SHIFT].sum(axis=(0, 1))
    return direct + through_shift


def cut_coefficients(labels, support):
    outside = sorted(set(range(11)).difference(support))
    inside_ids = labels[:, support] @ (9 ** np.arange(2, -1, -1))
    exterior_masks = (labels[:, outside] != 0) @ (1 << np.arange(8))
    counts = np.zeros((1 << 8, WHOLE_LABEL_COUNT), dtype=np.int16)
    np.add.at(counts, (exterior_masks[1:], inside_ids[1:]), 1)
    for i in range(8):
        half = 1 << i
        blocks = counts.reshape(-1, 2 * half, WHOLE_LABEL_COUNT)
        blocks[:, half:] += blocks[:, :half]

    cut_inner = np.array([sum(1 << i for i, site in enumerate(support) if site in cut) for cut in CUTS])
    cut_outer = [sum(1 << i for i, site in enumerate(outside) if site in cut) for cut in CUTS]
    row_masks = (LOCAL_LABELS != 0) @ (1 << np.arange(3))
    inside_rows = (row_masks & ~np.arange(8)[:, None] == 0) & (row_masks != 0)
    groups = np.eye(8)[cut_inner].T
    return cut_inner, counts[cut_outer].astype(float), inside_rows.astype(float), groups


def objective(unitary, coefficients, temperature, need_gradient=False):
    cut_inner, outside_counts, inside_rows, groups = coefficients
    matrix, shifted = transfer(unitary)
    defects = ((inside_rows @ np.abs(matrix)**2)[cut_inner] * outside_counts).sum(axis=1)
    worst = defects.max()
    weights = np.exp((defects - worst) / temperature)
    loss = worst + temperature * np.log(weights.mean()) + 0.1 * defects.mean()
    if not need_gradient:
        return loss, defects

    cut_gradient = weights / weights.sum() + 0.1 / len(CUTS)
    grouped = (groups * cut_gradient[None, :]) @ outside_counts
    matrix_gradient = 2 * (inside_rows.T @ grouped) * matrix
    return loss, defects, transfer_gradient(unitary, shifted, matrix_gradient)


def skew(matrix):
    return (matrix - matrix.conj().T) / 2


def gaussian(rng):
    return rng.normal(size=(27, 27)) + 1j * rng.normal(size=(27, 27))


def verify_gradient(coefficients, seed):
    rng = np.random.default_rng(seed + 1)
    unitary, _ = np.linalg.qr(gaussian(rng))
    direction = gaussian(rng)
    direction /= np.linalg.norm(direction)
    temperature = 0.07
    step = 1e-5
    _, _, gradient = objective(unitary, coefficients, temperature, need_gradient=True)
    predicted = np.vdot(gradient, direction).real
    plus, _ = objective(unitary + step * direction, coefficients, temperature)
    minus, _ = objective(unitary - step * direction, coefficients, temperature)
    observed = (plus - minus) / (2 * step)
    require(abs(predicted - observed) < 2e-7, "Transfer objective gradient failed the directional check")

    matrix, _ = transfer(unitary)
    for p, q in ((1, 303), (157, 12), (482, 113), (550, 650), (0, 0)):
        left = np.zeros((27, 27), dtype=complex)
        right = np.zeros((27, 27), dtype=complex)
        for label, weyl in ((p, left), (q, right)):
            weyl[PLUS[SHIFTS[label]], np.arange(27)] = ROOT ** (QN @ (LOCAL_LABELS[label] % 3) % 3)
        actual = np.vdot(right, unitary.conj().T @ left @ unitary) / 27
        require(abs(actual - matrix[p, q]) < 2e-12, f"Direct Weyl contraction differs at {(p, q)}")
    return float(abs(predicted - observed))


def score(defects):
    return float(defects.max()), float(defects.mean())


def fit(unitary, coefficients, iterations, temperature):
    _, defects = objective(unitary, coefficients, temperature)
    initial = score(defects)
    best = (initial, unitary.copy(), defects)
    accepted = 0
    for _ in range(iterations):
        loss, _, gradient = objective(unitary, coefficients, temperature, need_gradient=True)
        generator = skew(gradient @ unitary.conj().T)
        generator /= max(1, np.linalg.norm(generator))
        for step in (1, 0.5, 0.25, 0.125, 0.0625):
            update = step * generator / 2
            candidate = np.linalg.solve(IDENTITY + update, (IDENTITY - update) @ unitary)
            candidate_loss, defects = objective(candidate, coefficients, temperature)
            if candidate_loss < loss - 1e-12:
                unitary = candidate
                accepted += 1
                candidate_score = score(defects)
                if candidate_score < best[0]:
                    best = (candidate_score, unitary.copy(), defects)
                break
        else:
            break
    return best, {"initial_score": initial, "best_score": best[0], "accepted_steps": accepted}


def global_state(unitary, support):
    points = np.array(list(product(range(3), repeat=11)), dtype=np.int16)
    exponent = 2 * np.sum(points * (points @ np.asarray(DAHBI, dtype=np.int16)), axis=1) % 3
    seed = (ROOT ** exponent).reshape((3,) * 11)
    order = support + tuple(sorted(set(range(11)).difference(support)))
    flattened = seed.transpose(order).reshape(27, -1)
    return (unitary @ flattened).reshape((3,) * 11).transpose(np.argsort(order))


def verify_best(best, support):
    score_pair, unitary, defects = best
    unitarity_error = np.linalg.norm(unitary.conj().T @ unitary - IDENTITY)
    require(unitarity_error < 1e-10, "Best numerical gate lost unitarity")
    direct = evaluate(global_state(unitary, support))
    delta = np.max(np.abs(defects - np.array([cut["defect"] for cut in direct["cuts"]])))
    require(delta < 2e-10 and direct["cut_count"] == 462, "Direct evaluator disagrees with transfer objective")
    return {
        "score": score_pair,
        "cut_count": direct["cut_count"],
        "exact_ame_certificate": False,
        "max_disagreement_with_fixed_evaluator": float(delta),
        "unitarity_error": float(unitarity_error),
        "worst_cut": max(direct["cuts"], key=lambda cut: cut["defect"])["sites"],
        "unitary_real": unitary.real.tolist(),
        "unitary_imag": unitary.imag.tolist(),
    }


def representatives(path):
    groups = {}
    for mask in json.loads(path.read_text())["masks"]:
        if not mask["failed_hall"]:
            profile = tuple(row["required_columns"] for row in mask["hall"])
            groups.setdefault(profile, tuple(site - 1 for site in mask["sites"]))
    return groups


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("masks", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--iterations", type=int, required=True)
    args = parser.parse_args()
    rng = np.random.default_rng(args.seed)
    labels = graph_labels(DAHBI)
    temperature = 0.07
    baseline = np.array([2.0 if tuple(i + 1 for i in cut) in DAHBI_BAD_CUTS else 0.0 for cut in CUTS])
    output = {"seed": args.seed, "iterations": args.iterations, "temperature": temperature,
              "candidate_reports": []}
    for profile, support in representatives(args.masks).items():
        coefficients = cut_coefficients(labels, support)
        _, defects = objective(IDENTITY, coefficients, temperature)
        require(np.max(np.abs(defects - baseline)) < 1e-12, "Identity failed published-profile control")
        if not output["candidate_reports"]:
            output["gradient_check_absolute_error"] = verify_gradient(coefficients, args.seed)

        perturbed = skew(gaussian(rng))
        perturbed *= 0.65 * np.sqrt(27) / np.linalg.norm(perturbed)
        haar, triangular = np.linalg.qr(gaussian(rng))
        diagonal = np.diag(triangular)
        haar *= diagonal / np.abs(diagonal)
        starts = {"near_identity": expm(perturbed), "haar": haar}
        runs = {}
        best = (score(defects), IDENTITY, defects)
        best_start = "identity"
        for name, initial in starts.items():
            candidate, runs[name] = fit(initial, coefficients, args.iterations, temperature)
            if candidate[0] < best[0]:
                best = candidate
                best_start = name

        item = {"support": [i + 1 for i in support], "hall_profile": profile, "starts": runs,
                "best_start": best_start, "best": verify_best(best, support)}
        output["candidate_reports"].append(item)
        args.output.write_text(json.dumps(output, separators=(",", ":")) + "\n")
        print(json.dumps({**item, "best": {k: v for k, v in item["best"].items() if not k.startswith("unitary_")}}),
              flush=True)


if __name__ == "__main__":
    main()
