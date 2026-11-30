"""Check a lifted Weyl-weight witness and screen its transvection averages."""

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path


SCALE = 32
CAP = SCALE // 4
ROOT = Path(__file__).resolve().parents[1]


def projective_rays(dimension):
    # Match the order of the existing two-qutrit witness.
    return [
        (0,) * (dimension - 1 - length) + (1,) + tuple(reversed(tail))
        for length in reversed(range(dimension))
        for tail in product(range(3), repeat=length)
    ]


def pairing(u, v):
    half = len(u) // 2
    return sum(u[i] * v[i + half] - u[i + half] * v[i] for i in range(half)) % 3


def normalize(vector):
    first = next(value for value in vector if value)
    return tuple(first * value % 3 for value in vector)


def add(u, v, factor):
    return tuple((a + factor * b) % 3 for a, b in zip(u, v))


def geometry(rays, index):
    perpendicular = [
        {j for j, v in enumerate(rays) if pairing(u, v) == 0} for u in rays
    ]
    # Cache the spans of perpendicular pairs, then extend each plane by one ray.
    lines = {}
    for i, u in enumerate(rays):
        for j in perpendicular[i]:
            if i < j:
                v = rays[j]
                lines[i, j] = tuple(sorted((
                    i, j, index[normalize(add(u, v, 1))], index[normalize(add(u, v, 2))],
                )))
    lagrangians = set()
    for plane in set(lines.values()):
        i, j = plane[:2]
        for k in (perpendicular[i] & perpendicular[j]).difference(plane):
            span = {k, *plane}
            for r in plane:
                span.update(lines[min(r, k), max(r, k)])
            lagrangians.add(tuple(sorted(span)))
    if len(lagrangians) != 1120 or any(len(space) != 13 for space in lagrangians):
        raise ValueError("Unexpected Lagrangian geometry")
    return perpendicular, sorted(lagrangians)


def lifted_weights(rays):
    path = ROOT / "certificates/capped_weyl_zero_patterns.json"
    weights = json.loads(path.read_text())["weight_cap"]["weights"]
    logical_pair = dict(zip(projective_rays(4), map(Fraction, weights), strict=True))
    logical_pair[(0,) * 4] = Fraction(1)
    result = []
    for x0, x1, x2, z0, z1, z2 in rays:
        pair = (x0, x1, z0, z1)
        pair_weight = logical_pair[normalize(pair) if any(pair) else pair]
        single_weight = Fraction(1, 4) if x2 or z2 else Fraction(1)
        scaled = SCALE * pair_weight * single_weight
        if scaled.denominator != 1:
            raise ValueError("Lift does not have the expected denominator")
        result.append(int(scaled))
    return result


def verify(weights, scale, perpendicular, lagrangians):
    zeros = {i for i, w in enumerate(weights) if w == 0}
    if not all(0 <= w and 4 * w <= scale for w in weights):
        raise ValueError("Individual cap failed")
    if sum(weights) != 13 * scale:
        raise ValueError("Total Weyl weight failed")
    for i, neighbors in enumerate(perpendicular):
        if sum(weights[j] for j in neighbors) - 9 * weights[i] != 4 * scale:
            raise ValueError(f"Purity identity failed at ray {i}")
    if any(zeros.isdisjoint(space) for space in lagrangians):
        raise ValueError("A Lagrangian lacks a zero")
    return len(zeros)


def pure_planes(capped, rays, index, perpendicular):
    # A symplectic two-plane has subsystem purity one exactly when all four
    # weights hit the quarter cap.
    planes = set()
    for i, j in combinations(sorted(capped), 2):
        if j not in perpendicular[i]:
            span = {
                i, j, index[normalize(add(rays[i], rays[j], 1))],
                index[normalize(add(rays[i], rays[j], 2))],
            }
            if span <= capped:
                planes.add(tuple(sorted(span)))
    return planes


def screen(weights, rays, index, perpendicular, lagrangians):
    zeros = {i for i, w in enumerate(weights) if w == 0}
    capped = {i for i, w in enumerate(weights) if w == CAP}
    planes = pure_planes(capped, rays, index, perpendicular)
    zero_parts = [zeros.intersection(space) for space in lagrangians]
    covers = 0
    mixed = 0
    first = None
    for axis, direction in enumerate(rays):
        for coefficient in (1, 2):
            transformed = [
                weights[index[normalize(add(v, direction, coefficient * pairing(direction, v)))]]
                for v in rays
            ]
            if not all(any(transformed[i] == 0 for i in part) for part in zero_parts):
                continue
            covers += 1
            if any(all(transformed[i] == CAP for i in plane) for plane in planes):
                continue
            mixed += 1
            if first is None:
                averaged = [a + b for a, b in zip(weights, transformed)]
                zero_count = verify(averaged, 2 * SCALE, perpendicular, lagrangians)
                first = {"axis": list(rays[axis]), "coefficient": coefficient, "zero_rays": zero_count}
    return {
        "seed_pure_symplectic_planes": len(planes),
        "transvections_checked": 2 * len(rays),
        "cover_preserving_averages": covers,
        "averages_with_every_one_qutrit_subsystem_mixed": mixed,
        "first_mixed_average": first,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rays = projective_rays(6)
    index = {ray: i for i, ray in enumerate(rays)}
    perpendicular, lagrangians = geometry(rays, index)
    weights = lifted_weights(rays)
    report = {
        "rays": len(rays),
        "lagrangians": len(lagrangians),
        "seed_zero_rays": verify(weights, SCALE, perpendicular, lagrangians),
        **screen(weights, rays, index, perpendicular, lagrangians),
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
