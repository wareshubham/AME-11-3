"""Certify the single-site impurity bounds by rational simplex vertices."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def solve(rows, rhs):
    """Solve a square rational system, discarding singular systems."""
    matrix = [[Fraction(value) for value in row] + [Fraction(value)]
              for row, value in zip(rows, rhs, strict=True)]
    size = len(matrix)
    for pivot in range(size):
        choice = next((i for i in range(pivot, size) if matrix[i][pivot]), None)
        if choice is None:
            return None
        matrix[pivot], matrix[choice] = matrix[choice], matrix[pivot]
        scale = matrix[pivot][pivot]
        matrix[pivot] = [entry / scale for entry in matrix[pivot]]
        for i, row in enumerate(matrix):
            if i != pivot and row[pivot]:
                factor = row[pivot]
                matrix[i] = [a - factor*b for a, b in zip(row, matrix[pivot], strict=True)]
    return tuple(row[-1] for row in matrix)


def sorted_misses(increments):
    total = Fraction(0)
    for value in increments[:-1]:
        total += value
        yield total


def cuts(size, include_total):
    weights = [tuple(max(5 - i, 0) for i in range(size + 1))]
    bounds = [Fraction(1, 2)]
    if include_total:
        weights.append(tuple(size - i for i in range(size + 1)))
        bounds.append(Fraction(7, 6))
    return weights, bounds


def vertices(size, weights, bounds):
    number = size + 1
    result = set()
    # At a vertex, the nonzero coordinates are uniquely determined by
    # the simplex equality and a linearly independent set of tight cuts.
    for support_size in range(1, len(weights) + 2):
        for support in combinations(range(number), support_size):
            for active in combinations(range(len(weights)), support_size - 1):
                rows = [[1] * support_size]
                rows.extend([weights[i][j] for j in support] for i in active)
                rhs = [Fraction(1, 2), *(bounds[i] for i in active)]
                values = solve(rows, rhs)
                if values is None or any(v <= 0 for v in values):
                    continue
                if any(sum(row[j]*value for j, value in zip(support, values, strict=True)) < lower
                       for row, lower in zip(weights, bounds, strict=True)):
                    continue
                increments = [Fraction(0)] * number
                for j, value in zip(support, values, strict=True):
                    increments[j] = value
                result.add(tuple(sorted_misses(increments)))
    return result


def impurity(misses):
    return sum(2*p*(1-p) for p in misses)


def minimum(size, include_total):
    candidates = vertices(size, *cuts(size, include_total))
    value = min(map(impurity, candidates))
    minimizers = sorted([str(q) for q in point] for point in candidates if impurity(point) == value)
    return {"minimum": str(value), "vertices": len(candidates), "minimizers": minimizers}


def certificate():
    section = minimum(11, True)
    clamped = minimum(10, False)
    lower = min(Fraction(section["minimum"]), Fraction(clamped["minimum"]) + Fraction(1, 2))
    return {"eleven_sites_two_cuts": section, "ten_sites_one_cut": clamped,
            "total_impurity_lower_bound": str(lower), "parent_gap_upper_bound": str(36 / (66 + 3*lower))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    report = json.dumps(certificate(), sort_keys=True) + "\n"
    args.output.write_text(report)
    print(report, end="")
