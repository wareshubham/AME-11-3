"""Certify a plane-free rational relaxation for three logical qutrits."""

import argparse
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path


def add(u, v):
    return tuple((a + b) % 3 for a, b in zip(u, v))


def neg(u):
    return tuple(-a % 3 for a in u)


def pairing(u, v):
    return sum(u[i] * v[i + 1] - v[i] * u[i + 1] for i in (0, 2, 4)) % 3


def mask(points):
    return sum(1 << r for r in points)


def geometry():
    rays = [
        (0,) * i + (1,) + suffix
        for i in range(6)
        for suffix in product(range(3), repeat=5 - i)
    ]
    index = {v: r for r, u in enumerate(rays) for v in (u, neg(u))}
    perpendicular = [
        mask(j for j, v in enumerate(rays) if pairing(u, v) == 0) for u in rays
    ]

    @cache
    def sums(i, j):
        u, v = rays[i], rays[j]
        return index[add(u, v)], index[add(u, neg(v))]

    spans = [set(), set()]
    for i, j in combinations(range(len(rays)), 2):
        kind = int(bool(perpendicular[i] & (1 << j)))
        spans[kind].add(tuple(sorted((i, j, *sums(i, j)))))

    lagrangians = set()
    for line in sorted(spans[1]):
        i, j = line[:2]
        u, v = rays[i], rays[j]
        vectors = [(0,) * 6] + [w for a in line for w in (rays[a], neg(rays[a]))]
        candidates = perpendicular[i] & perpendicular[j] & ~mask(line)
        while candidates:
            low = candidates & -candidates
            candidates -= low
            r = low.bit_length() - 1
            # Use the first two independent rays of each Lagrangian as its base.
            if r < i:
                continue
            new = [index[add(rays[r], w)] for w in vectors]
            if min(new) < j:
                continue
            lagrangians.add(mask((*line, *new)))

    if (len(rays), len(spans[0]), len(spans[1]), len(lagrangians)) != (364, 7371, 3640, 1120):
        raise ValueError("Unexpected symplectic incidence counts")
    return rays, perpendicular, sorted(spans[0]), sorted(lagrangians)


def search(rays, perpendicular, symplectic_planes, lagrangians):
    index = {r: i for i, r in enumerate(rays)}
    local_rays = ((1, 0), (1, 1), (1, 2), (0, 1))
    zero = (0, 0)
    first = [
        tuple(sorted(index[u + (u if k == 1 else zero) + (u if k == 2 else zero)] for u in local_rays))
        for k in range(3)
    ]
    if any(plane not in symplectic_planes for plane in first):
        raise ValueError("Invalid specified symplectic plane")

    def orthogonal(plane):
        return perpendicular[plane[0]] & perpendicular[plane[1]]

    support = 0
    first_points = 0
    first_perps = 0
    for plane in first:
        support |= mask(plane) | orthogonal(plane)
        first_points |= mask(plane)
        first_perps |= orthogonal(plane)

    for plane in symplectic_planes:
        points, orth = mask(plane), orthogonal(plane)
        if points & (first_points | first_perps) or first_points & orth:
            continue
        union = support | points | orth
        if all(line & union != line for line in lagrangians):
            return [*first, plane]
    return first


def verify(summands, perpendicular, symplectic_planes, lagrangians):
    # Integer units of 1/(4 times the number of summands).
    scale = 4 * len(summands)
    weights = [0] * len(perpendicular)
    for plane in summands:
        plane = tuple(plane)
        if plane not in symplectic_planes:
            raise ValueError("Summand is not a nondegenerate two-dimensional space")
        ortho = perpendicular[plane[0]] & perpendicular[plane[1]]
        for r in range(len(weights)):
            weights[r] += 3 if r in plane else int(bool(ortho & (1 << r)))
    if sum(weights) != 13 * scale:
        raise ValueError("Incorrect total weight")
    for v, ortho in enumerate(perpendicular):
        if sum(w for r, w in enumerate(weights) if ortho & (1 << r)) - 9 * weights[v] != 4 * scale:
            raise ValueError(f"Incorrect purity identity at ray {v}")
    support = mask(i for i, w in enumerate(weights) if w)
    max_lagrangian_support = max((line & support).bit_count() for line in lagrangians)
    if max_lagrangian_support >= 13:
        raise ValueError("Witness contains a complete commuting subspace")
    return {
        "summands": [list(p) for p in summands],
        "denominator": scale,
        "max_weight_numerator": max(weights),
        "max_one_qutrit_weight_numerator": max(sum(weights[r] for r in p) for p in symplectic_planes),
        "zero_directions": weights.count(0),
        "max_lagrangian_support": max_lagrangian_support,
        "lagrangians": len(lagrangians),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    rays, perpendicular, symplectic_planes, lagrangians = geometry()
    if args.verify:
        expected = json.loads(args.artifact.read_text())
        summands = expected["summands"]
    else:
        summands = search(rays, perpendicular, symplectic_planes, lagrangians)
    result = verify(summands, perpendicular, symplectic_planes, lagrangians)
    if args.verify and result != expected:
        raise ValueError("Stored summary and recomputed witness disagree")
    if not args.verify:
        args.artifact.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
