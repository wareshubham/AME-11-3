"""Numerical AME candidate search with one flattening constrained exactly in the model."""

import argparse
from itertools import combinations
import json
from pathlib import Path
from time import monotonic

import numpy as np

from evaluator.numerical import evaluate


def retract(matrix, rows):
    orthogonal, triangular = np.linalg.qr(matrix.conj().T, mode="reduced")
    diagonal = np.diag(triangular)
    phases = np.divide(diagonal, abs(diagonal), out=np.ones_like(diagonal), where=diagonal != 0)
    return (orthogonal * phases).conj().T / np.sqrt(rows)


def tangent(state, gradient, rows):
    product = gradient @ state.conj().T
    return gradient - (rows / 2) * (product + product.conj().T) @ state


class Cut:
    def __init__(self, subset, sites, dimension):
        self.axes = (*subset, *(i for i in range(sites) if i not in subset))
        self.inverse = np.argsort(self.axes)
        self.shape = (dimension,) * sites
        self.rows = dimension**len(subset)
        self.target = np.eye(self.rows) / self.rows

    def residual(self, state):
        flat = state.reshape(self.shape).transpose(self.axes).reshape(self.rows, -1)
        return flat, flat @ flat.conj().T - self.target

    def gradient(self, state):
        flat, difference = self.residual(state)
        gradient = 4 * self.rows * (difference @ flat)
        return gradient.reshape(self.shape).transpose(self.inverse).reshape(state.shape)


def validate():
    rng = np.random.default_rng(42)
    state = retract(rng.normal(size=(2, 4)) + 1j * rng.normal(size=(2, 4)), 2)
    cut = Cut((1,), 3, 2)
    direction = rng.normal(size=state.shape) + 1j * rng.normal(size=state.shape)

    def loss(matrix):
        return 2 * np.linalg.norm(cut.residual(matrix)[1])**2

    step = 1e-6
    numerical = (loss(state + step * direction) - loss(state - step * direction)) / (2 * step)
    analytic = np.vdot(cut.gradient(state), direction).real
    if not np.isclose(numerical, analytic, atol=1e-8, rtol=1e-6):
        raise ValueError("Cut gradient failed its finite-difference control")
    projected = tangent(state, cut.gradient(state), 2)
    if np.linalg.norm(projected @ state.conj().T + state @ projected.conj().T) > 1e-12:
        raise ValueError("Tangent projection failed")
    if np.linalg.norm(state @ state.conj().T - np.eye(2) / 2) > 1e-12:
        raise ValueError("Retraction did not preserve the fixed marginal")
    bell = np.eye(3) / np.sqrt(3)
    if evaluate(bell, n=2, d=3)["max_defect"] > 1e-28:
        raise ValueError("Bell control failed")


def summarize(state, sites, dimension):
    assessment = evaluate(state, n=sites, d=dimension)
    return assessment, (assessment["max_defect"], assessment["mean_defect"])


def run(args):
    sites, dimension = args.sites, args.dimension
    if sites < 3 or dimension < 2:
        raise ValueError("Use at least three sites and a local dimension of at least two")
    k = sites // 2
    rows, columns = dimension**k, dimension**(sites - k)
    cuts = {subset: Cut(subset, sites, dimension) for subset in combinations(range(sites), k)}
    fixed = tuple(range(k))
    target = np.eye(rows) / rows
    runs = []
    best = None
    for seed in args.seeds:
        rng = np.random.default_rng(seed)
        state = retract(rng.standard_normal((rows, columns)) + 1j * rng.standard_normal((rows, columns)), rows)
        start = monotonic()
        checkpoints = []
        speed = args.step
        assessment, score = summarize(state, sites, dimension)
        for epoch in range(args.epochs + 1):
            fixed_defect = float(np.linalg.norm(state @ state.conj().T - target))
            record = {"epoch": epoch, "max_defect": score[0], "mean_defect": score[1],
                      "cut_count": assessment["cut_count"], "fixed_residual": fixed_defect}
            checkpoints.append(record)
            print(json.dumps({"seed": seed, **record}), flush=True)
            if best is None or score < best:
                best = score
                with args.candidate.open("wb") as file:
                    np.save(file, state.reshape((dimension,) * sites), allow_pickle=False)
            report = {"scope": "numerical_diagnostic", "sites": sites, "dimension": dimension,
                      "best_max_defect": best[0], "best_mean_defect": best[1],
                      "runs": runs + [{"seed": seed, "checkpoints": checkpoints}]}
            args.output.write_text(json.dumps(report, indent=2) + "\n")
            if epoch == args.epochs or monotonic() - start >= args.seconds_per_seed:
                break
            worst = sorted((entry for entry in assessment["cuts"] if tuple(entry["sites"]) != fixed),
                           key=lambda entry: (-entry["defect"], entry["sites"]))[:args.batch]
            old = state
            for _ in range(args.steps_per_epoch):
                gradient = sum(cuts[tuple(entry["sites"])].gradient(state) for entry in worst) / len(worst)
                state = retract(state - speed * tangent(state, gradient, rows), rows)
            new_assessment, new_score = summarize(state, sites, dimension)
            if new_score <= score:
                assessment, score = new_assessment, new_score
                speed = min(args.step, speed * 1.15)
            else:
                state = old
                speed /= 2
        runs.append({"seed": seed, "checkpoints": checkpoints})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--sites", type=int, default=11)
    parser.add_argument("--dimension", type=int, default=3)
    parser.add_argument("--seeds", nargs="+", type=int, default=[0, 1, 2])
    parser.add_argument("--epochs", type=int, default=32)
    parser.add_argument("--steps-per-epoch", type=int, default=3)
    parser.add_argument("--seconds-per-seed", type=float, default=100)
    parser.add_argument("--batch", type=int, default=12)
    parser.add_argument("--step", type=float, default=0.1)
    args = parser.parse_args()
    validate()
    if args.control:
        print("Fixed-cut, tangent, cut-gradient and Bell controls passed.")
    else:
        if args.output is None or args.candidate is None or min(args.epochs, args.steps_per_epoch, args.batch) < 1:
            parser.error("Use --output, --candidate, and positive iteration and batch counts.")
        run(args)


if __name__ == "__main__":
    main()
