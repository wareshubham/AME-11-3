"""Verify the impurity minima by successive exact simplex clipping."""

import argparse
from fractions import Fraction
import json
from pathlib import Path


def clip(points, coefficients, lower):
    """Keep old feasible generators and intersections of crossing segments."""
    values = {p: sum(x*y for x, y in zip(coefficients, p, strict=True)) - lower for p in points}
    inside = {p for p, val in values.items() if val >= 0}
    for p, a in values.items():
        if a <= 0:
            continue
        for q, b in values.items():
            if b < 0:
                inside.add(tuple((a*y - b*x)/(a-b) for x, y in zip(p, q, strict=True)))
    return inside


def independent_minimum(n, with_total):
    coordinates = range(n + 1)
    simplex = {tuple(Fraction(i == j, 2) for j in coordinates) for i in coordinates}
    polytope = clip(simplex, [max(5-i, 0) for i in coordinates], Fraction(1, 2))
    if with_total:
        polytope = clip(polytope, [n-i for i in coordinates], Fraction(7, 6))
    candidates = {}
    for p in polytope:
        q = tuple(sum(p[:i]) for i in range(1, n + 1))
        candidates[q] = 2*(sum(q) - sum(x*x for x in q))
    lower = min(candidates.values())
    minimizers = sorted([str(x) for x in q] for q, obj in candidates.items() if obj == lower)
    return lower, minimizers, len(candidates)


def verify(report):
    bounds = []
    sizes = {}
    for field, n, with_total in (("eleven_sites_two_cuts", 11, True), ("ten_sites_one_cut", 10, False)):
        minimum, minimizers, size = independent_minimum(n, with_total)
        if str(minimum) != report[field]["minimum"] or minimizers != report[field]["minimizers"]:
            raise ValueError("The independently clipped polytope disagrees")
        sizes[field] = size
        bounds.append(minimum)
    lower = min(bounds[0], bounds[1] + Fraction(1, 2))
    if str(lower) != report["total_impurity_lower_bound"]:
        raise ValueError("Incorrect combined impurity bound")
    if str(36 / (66 + 3*lower)) != report["parent_gap_upper_bound"]:
        raise ValueError("Gap calculation disagrees")
    return {"verified": True, "independent_clipping": sizes, "minimum": str(lower),
            "gap_upper_bound": report["parent_gap_upper_bound"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(json.loads(args.report.read_text())), sort_keys=True))
