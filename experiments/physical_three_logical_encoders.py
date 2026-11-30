"""Exact Weyl-zero screen for a specified family of ternary graph encoders."""

import argparse
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

import numpy as np

from three_logical_qutrits import add, geometry, neg, pairing


GRAPH_ROWS = (
    "01021021000", "10102210000", "01012100010", "20102202022",
    "12220220001", "02122022210", "21002200201", "10020200222",
    "00000222011", "00120102100", "00021012100",
)
ANCHOR_ROWS = ("11200101100", "11200110121")
POWERS = 3 ** np.arange(5, -1, -1)
RAY_COUNT = 364


def rref(matrix):
    a = matrix.copy()
    transform = np.eye(a.shape[0], dtype=np.int16)
    pivots = []
    for col in range(a.shape[1]):
        rank = len(pivots)
        candidates = np.flatnonzero(a[rank:, col])
        if not len(candidates):
            continue
        pivot = rank + candidates[0]
        a[[rank, pivot]] = a[[pivot, rank]]
        transform[[rank, pivot]] = transform[[pivot, rank]]
        scale = a[rank, col]
        a[rank] = a[rank] * scale % 3
        transform[rank] = transform[rank] * scale % 3
        factors = a[:, col].copy()
        factors[rank] = 0
        a = (a - factors[:, None] * a[rank]) % 3
        transform = (transform - factors[:, None] * transform[rank]) % 3
        pivots.append(col)
    return a, transform, pivots


def kernel(reduced, pivots):
    columns = reduced.shape[1]
    free = [i for i in range(columns) if i not in pivots]
    basis = np.zeros((len(free), columns), dtype=np.int16)
    for i, f in enumerate(free):
        basis[i, f] = 1
        basis[i, pivots] = -reduced[:len(pivots), f] % 3
    return basis


def canonical_rays(length):
    return [
        (0,) * i + (1,) + suffix
        for i in range(length)
        for suffix in product(range(3), repeat=length - i - 1)
    ]


def lookup_table():
    table = np.full(729, RAY_COUNT, dtype=int)
    for index, ray in enumerate(canonical_rays(6)):
        table[np.dot(ray, POWERS)] = index
        table[np.dot(neg(ray), POWERS)] = index
    return table


def syndrome_extensions(anchor):
    # Normalize a complement by setting the two pivot coordinates to zero.
    _, _, pivots = rref(anchor.T)
    if len(pivots) != 2:
        raise ValueError("Anchor syndromes are dependent")
    free = [i for i in range(11) if i not in pivots]
    extensions = np.zeros((9841, 11), dtype=np.int16)
    extensions[:, free] = canonical_rays(9)
    return extensions


def stabilizer_dimensions(graph, anchor, extensions, inside, outside):
    equations = np.vstack((graph[np.ix_(outside, inside)], anchor[inside].T))
    reduced, _, pivots = rref(equations)
    basis = kernel(reduced, pivots)
    nonzero_functional = (extensions[:, inside] @ basis.T % 3 != 0).any(axis=1)
    return len(basis) - nonzero_functional.astype(np.int8)


def logical_labels(vectors, inside, anchor, g):
    """Map cut solutions (x, t_0, t_1) to logical shift/phase labels."""
    x = vectors[..., :len(inside)]
    phases = x @ anchor[inside]
    last_phase = (x * g).sum(axis=-1) % 3
    labels = np.zeros((*last_phase.shape, 6), dtype=np.int16)
    labels[..., 0] = vectors[..., -2]
    labels[..., 1] = phases[..., 0]
    labels[..., 2] = vectors[..., -1]
    labels[..., 3] = phases[..., 1]
    labels[..., 5] = last_phase
    return labels % 3


def force_cut(allowed, selected, graph, anchor, extensions, inside, outside, table):
    if not len(selected):
        return
    equations = np.column_stack((graph[np.ix_(outside, inside)], anchor[outside]))
    reduced, transform, pivots = rref(equations)
    basis = kernel(reduced, pivots)
    coefficients = np.array(list(product(range(3), repeat=len(basis))), dtype=np.int16)
    base = coefficients @ basis % 3
    g = extensions[selected]
    # The solutions for t_2 = 0 come from the fixed kernel.
    labels = logical_labels(base, inside, anchor, g[:, None, inside])
    allowed[selected[:, None], table[labels @ POWERS]] = False
    # A single affine translate handles t_2 = 1. Its inverse handles t_2 = 2.
    transformed = (-g[:, outside] @ transform.T) % 3
    soluble = (transformed[:, len(pivots):] == 0).all(axis=1)
    particular = np.zeros((soluble.sum(), equations.shape[1]), dtype=np.int16)
    particular[:, pivots] = transformed[soluble, :len(pivots)]
    vectors = (particular[:, None, :] + base[None, :, :]) % 3
    labels = logical_labels(vectors, inside, anchor, g[soluble][:, None, inside])
    labels[..., 4] = 1
    allowed[selected[soluble, None], table[labels @ POWERS]] = False


def cut_vectors(inside, outside, graph):
    vectors = np.array(list(product(range(3), repeat=len(inside))), dtype=np.int16)
    cross = vectors @ graph[np.ix_(inside, outside)] % 3
    return vectors, cross


def direct_stabilizer_dimensions(graph, anchor, extensions, inside, outside):
    vectors, cross = cut_vectors(inside, outside, graph)
    fixed = vectors[(cross == 0).all(axis=1) & (vectors @ anchor[inside] % 3 == 0).all(axis=1)]
    sizes = (extensions[:, inside] @ fixed.T % 3 == 0).sum(axis=1)
    dimensions = np.searchsorted([1, 3, 9, 27, 81, 243, 729], sizes)
    if np.any(3 ** dimensions != sizes):
        raise ValueError("Invalid ternary stabilizer size")
    return dimensions


def direct_force_cut(allowed, selected, graph, anchor, extensions, inside, outside, table):
    """Independently enumerate x on the cut and match its exterior syndrome."""
    if not len(selected):
        return
    vectors, cross = cut_vectors(inside, outside, graph)
    powers = 3 ** np.arange(len(outside) - 1, -1, -1)
    keys = ((-cross) % 3) @ powers
    buckets = np.full((3 ** len(outside), np.bincount(keys).max()), -1, dtype=int)
    offsets = np.zeros(len(buckets), dtype=int)
    for i, key in enumerate(keys):
        buckets[key, offsets[key]] = i
        offsets[key] += 1

    syndromes = np.array(list(product(range(3), range(3), range(2))), dtype=np.int16)
    g = extensions[selected]
    t = syndromes[:, :2] @ anchor[outside].T
    desired = ((t + g[:, None, outside] * syndromes[:, 2, None]) % 3) @ powers
    indices = buckets[desired]
    i, j, k = np.nonzero(indices >= 0)
    x = vectors[indices[i, j, k]]
    logical = np.empty((len(i), 6), dtype=np.int16)
    logical[:, 0::2] = syndromes[j]
    logical[:, 1:4:2] = x @ anchor[inside] % 3
    logical[:, 5] = (x * g[i][:, inside]).sum(axis=1) % 3
    allowed[selected[i], table[logical @ POWERS]] = False


def fibers_by_ray(rays, lagrangians):
    index = {v: i for i, u in enumerate(rays) for v in (u, neg(u))}
    pencils = [[] for _ in rays]
    for line in lagrangians:
        points = [i for i in range(len(rays)) if (line >> i) & 1]
        for v in points:
            remaining = set(points) - {v}
            fibers = []
            while remaining:
                u = min(remaining)
                fiber = (u, index[add(rays[u], rays[v])], index[add(rays[u], neg(rays[v]))])
                remaining.difference_update(fiber)
                fibers.append(fiber)
            pencils[v].append(fibers)
    data = np.array(pencils)
    if data.shape != (364, 40, 4, 3):
        raise ValueError("Unexpected quotient geometry")
    return data


def screen(direct=False):
    dimensions = direct_stabilizer_dimensions if direct else stabilizer_dimensions
    force = direct_force_cut if direct else force_cut
    graph = np.array([list(s) for s in GRAPH_ROWS], dtype=np.int16)
    anchor = np.array([list(s) for s in ANCHOR_ROWS], dtype=np.int16).T
    if not np.array_equal(graph, graph.T) or np.any(graph.diagonal()):
        raise ValueError("Invalid graph")
    extensions = syndrome_extensions(anchor)
    size = len(extensions)
    five_bad = np.zeros(size, dtype=bool)
    six_bad = np.zeros(size, dtype=bool)
    cuts = []
    for inside in combinations(range(11), 5):
        idx = list(inside)
        other = [i for i in range(11) if i not in inside]
        five_bad |= dimensions(graph, anchor, extensions, idx, other) > 0
        six_dim = dimensions(graph, anchor, extensions, other, idx)
        six_bad |= six_dim > 1
        cuts.append((idx, other, six_dim == 1))

    six_bad &= ~five_bad
    viable = np.flatnonzero(~(five_bad | six_bad))
    allowed = np.ones((size, RAY_COUNT + 1), dtype=bool)
    table = lookup_table()
    for inside, other, six in cuts:
        force(allowed, viable, graph, anchor, extensions, inside, other, table)
        force(allowed, viable[six[viable]], graph, anchor, extensions, other, inside, table)
    allowed = allowed[:, :RAY_COUNT]
    counts = allowed[viable].sum(axis=1)
    mass_bad = counts < 13
    remaining = viable[~mass_bad]

    rays = canonical_rays(6)
    # Removing the diagonal, each row needs at least four allowed directions.
    orthogonal = np.array([[i != j and pairing(u, v) == 0 for j, v in enumerate(rays)]
                           for i, u in enumerate(rays)], dtype=np.int16)
    neighbors = allowed[remaining].astype(np.int16) @ orthogonal.T
    perpendicular_bad = (neighbors < 4).any(axis=1)
    remaining = remaining[~perpendicular_bad]

    quotient_bad = 0
    if len(remaining):
        _, _, _, lagrangians = geometry()
        pencils = fibers_by_ray(rays, lagrangians)
        survivors = []
        for h in remaining:
            good = allowed[h][pencils].any(axis=3).all(axis=2).any(axis=1)
            if good.all():
                survivors.append(h)
            else:
                quotient_bad += 1
        remaining = survivors

    packed_masks = np.packbits(allowed[viable], axis=1)
    report = {
        "allowed_masks_sha256": sha256(packed_masks.tobytes()).hexdigest(),
        "graph_rows": list(GRAPH_ROWS),
        "anchor_syndromes": list(ANCHOR_ROWS),
        "syndrome_spaces": size,
        "low_weight_stabilizer": int(five_bad.sum()),
        "six_site_stabilizer_rank": int(six_bad.sum()),
        "too_few_allowed_rays": int(mass_bad.sum()),
        "perpendicular_weight_obstruction": int(perpendicular_bad.sum()),
        "conditional_quotient_obstruction": quotient_bad,
        "max_allowed_rays_after_stabilizer_screen": int(counts.max()) if len(counts) else None,
        "surviving_extension_vectors": ["".join(map(str, extensions[h])) for h in remaining],
    }
    return report, packed_masks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    report, masks = screen()
    if args.verify:
        direct_report, direct_masks = screen(direct=True)
        if report != direct_report or not np.array_equal(masks, direct_masks):
            raise ValueError("Direct cut enumeration and row reduction disagree")
        if report != json.loads(args.artifact.read_text()):
            raise ValueError("Recomputed screen differs from stored result")
    else:
        args.artifact.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({**report, "survivors": len(report["surviving_extension_vectors"])}))


if __name__ == "__main__":
    main()
