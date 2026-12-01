"""Exact Hamming-shell caps for simultaneous prediction from five qutrits."""
import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from math import comb, prod
from pathlib import Path


def cap(sites, strength):
    # Evaluate each dual polynomial on the full binomial law. Strength-wise
    # uniformity fixes the same expectation for its degree at most strength.
    law = [Q(comb(sites, k) * 2**k, 3**sites) for k in range(sites + 1)]
    candidates = []
    for roots in combinations(range(1, sites + 1), strength):
        values = [prod(Q(root - k, root) for root in roots) for k in range(sites + 1)]
        if min(values) < 0:
            continue
        candidates.append((sum(weight * value for weight, value in zip(law, values)), roots))
    return min(candidates)


def screen():
    results = {}
    for extensions in range(1, 7):
        rows = []
        for strength in range(1, 6):
            point, roots = cap(strength + extensions, strength)
            rows.append({"strength": strength, "roots": roots, "point_cap": str(point),
                         "sum_loss_lower": str(max(Q(0), 1 - 3**strength * point))})
        results[str(extensions)] = rows
    return results


def verify(report):
    # Replay using the fixed binomial moments and the forward-difference
    # basis rather than the binomial-law expectation used to search.
    for extensions, rows in report.items():
        for row in rows:
            strength = row["strength"]
            sites = int(extensions) + strength
            roots = row["roots"]
            assert len(set(roots)) == len(roots) == strength and all(0 < r <= sites for r in roots)
            values = [prod(Q(r - k, r) for r in roots) for k in range(sites + 1)]
            assert values[0] == 1 and all(v >= 0 for v in values)
            differences = values[:strength + 1]
            point = Q(0)
            for degree in range(strength + 1):
                point += differences[0] * comb(sites, degree) * Q(2, 3)**degree
                differences = [b - a for a, b in zip(differences, differences[1:])]
            assert point == Q(row["point_cap"])
            assert max(Q(0), 1 - 3**strength * point) == Q(row["sum_loss_lower"])
    assert Q(report["3"][1]["sum_loss_lower"]) == Q(1, 3)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("artifact", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    if args.verify:
        verify(json.loads(args.artifact.read_text()))
        print("Exact Hamming-shell inequalities verified.")
    else:
        results = screen()
        verify(results)
        args.artifact.write_text(json.dumps(results, indent=2) + "\n")
