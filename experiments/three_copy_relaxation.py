"""Find and exactly verify count distributions for the three-copy relaxation."""

import argparse
from fractions import Fraction
from math import comb, factorial, prod
import json
from pathlib import Path

N = 11
K = 5
LOCAL_RANKS = (10, 1, 8, 8)
MODES = ("diagonal", "symmetric_extension")


def compositions(total):
    for first in range(total + 1):
        for second in range(total - first + 1):
            for third in range(total - first - second + 1):
                yield (first, second, third, total - first - second - third)


def flipped(count):
    a, b, plus, minus = count
    return (a, b, minus, plus)


def legal_count(count):
    _, antisym, plus, minus = count
    return (plus - minus) % 3 == 0 and (plus + minus > 0 or antisym % 2 == 0)


def count_coeff(full, observed):
    return prod(comb(a, b) for a, b in zip(full, observed))


def equations(mode):
    counts = [count for count in compositions(N) if legal_count(count)]
    matrix, rhs = [], []
    for observed in compositions(K):
        matrix.append([count_coeff(full, observed) for full in counts])
        multiplicity = factorial(K) // prod(factorial(a) for a in observed)
        numerator = comb(N, K) * multiplicity * prod(
            rank**power for rank, power in zip(LOCAL_RANKS, observed)
        )
        rhs.append(Fraction(numerator, sum(LOCAL_RANKS)**K))
        if mode == "symmetric_extension" and sum(observed[2:]) > 0 and (
            observed[2] - observed[3]
        ) % 3 == 0:
            matrix.append([
                (-1)**((full[1] - observed[1]) % 2) * count_coeff(full, observed)
                if full[2:] == observed[2:] else 0
                for full in counts
            ])
            rhs.append(Fraction(0))
    return counts, matrix, rhs


def verify(certificate):
    mode = certificate["mode"]
    if mode not in MODES:
        raise ValueError("Unknown relaxation")
    counts, matrix, rhs = equations(mode)
    allowed = set(counts)
    weights = {}
    for entry in certificate["weights"]:
        count = tuple(entry["count"])
        weight = Fraction(entry["weight"])
        if count not in allowed or count in weights or weight <= 0:
            raise ValueError("Invalid count or weight")
        weights[count] = weight
    if sum(weights.values()) != 1:
        raise ValueError("Weights do not sum to one")
    if any(weights.get(flipped(count), 0) != weight for count, weight in weights.items()):
        raise ValueError("Distribution must be invariant under exchanging the charges")
    values = [weights.get(count, 0) for count in counts]
    if any(
        sum(c * x for c, x in zip(row, values)) != target
        for row, target in zip(matrix, rhs)
    ):
        raise ValueError("A marginal equation does not hold exactly")
    return {"verified": True, "mode": mode, "equations": len(rhs), "nonzero_counts": len(weights)}


def solve_mode(mode):
    # The numerical solver only proposes a support. Exact arithmetic recovers
    # and checks the actual certificate on that support.
    import numpy as np
    from scipy.optimize import linprog
    from sympy import Matrix

    counts, matrix, rhs = equations(mode)
    result = linprog(np.zeros(len(counts)), A_eq=matrix, b_eq=[float(x) for x in rhs], method="highs")
    if not result.success:
        return None, {"mode": mode, "solver_status": int(result.status), "message": result.message}
    for threshold in (1e-10, 1e-12, 0):
        support = [i for i, value in enumerate(result.x) if value > threshold]
        try:
            exact, parameters = Matrix([[row[i] for i in support] for row in matrix]).gauss_jordan_solve(
                Matrix(rhs)
            )
        except ValueError:
            continue
        if len(parameters):
            continue
        weights = {}
        for i, value in zip(support, exact):
            weight = Fraction(int(value.p), int(value.q))
            if weight:
                weights[counts[i]] = weight
        if any(weight < 0 for weight in weights.values()):
            continue
        symmetric = {
            count: (weights.get(count, 0) + weights.get(flipped(count), 0)) / 2
            for count in counts
            if count in weights or flipped(count) in weights
        }
        certificate = {
            "mode": mode,
            "weights": [
                {"count": list(count), "weight": str(weight)} for count, weight in symmetric.items()
            ],
        }
        return certificate, verify(certificate)
    return None, {"mode": mode, "solver_status": int(result.status), "exact_recovery": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--find", type=Path, help="find and save an exact rational witness")
    action.add_argument("--verify", type=Path, help="check a saved witness using only exact arithmetic")
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify(json.loads(args.verify.read_text())), sort_keys=True))
        return 0
    for mode in reversed(MODES):
        certificate, status = solve_mode(mode)
        print(json.dumps(status, sort_keys=True))
        if certificate is not None:
            args.find.write_text(json.dumps(certificate, indent=2) + "\n")
            return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
