"""Verify every harmonic projection cap by a fixed-word overlap recurrence."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import permutations
import json
from math import isqrt, prod
from pathlib import Path

from four_copy_pair_exchange import exchanged, quotient
from four_copy_paired_swaps import OUTCOMES, PAIRINGS, build_model, collapse, multinomial


LABELS = ((0,), (1, 2, 3), (4, 5), (6, 7, 8))
NORMS = tuple(sum(value**2 for value in row[3]) for row in OUTCOMES)
CHARACTERS = ((1, 1, 1, 1, 1), (3, 1, -1, 0, -1), (2, 0, 2, -1, 0), (3, -1, -1, 0, 1))
PAIR_WEIGHTS = tuple(1 if g == h else 2 for g in range(24) for h in range(g+1))


def rank(irrep_counts):
    total = sum(size * prod(characters[i]**count for characters, count in zip(CHARACTERS, irrep_counts))
                for i, size in enumerate((1, 6, 3, 8, 6)))
    if total < 0 or total % 24:
        raise ValueError("Invalid character-table rank")
    return total // 24


def overlaps():
    result = [[] for _ in LABELS]
    for perm in permutations(range(4)):
        inverse = [perm.index(i) for i in range(4)]
        transformed = [tuple(sorted(tuple(sorted(inverse[k] for k in pair)) for pair in pairing))
                       for pairing in PAIRINGS]
        pairing_inverse = [PAIRINGS.index(pairing) for pairing in transformed]
        parity = (-1)**sum(a > b for i, a in enumerate(perm) for b in perm[i+1:])
        for irrep, (indices, action) in enumerate(zip(LABELS, ((0,), inverse, pairing_inverse, inverse))):
            phase = parity if irrep == 3 else 1
            vectors = [OUTCOMES[i][3] for i in indices]
            result[irrep].append(tuple(phase * sum(a * right[j] for a, j in zip(left, action, strict=True))
                                       for left in vectors for right in vectors))
    return result


@cache
def right_assignments(count, products):
    """Sum over right words while fixing the left word in one canonical order."""
    width = len(count)
    coefficients = {(0,) * width: 1}
    for left, multiplicity in enumerate(count):
        for _ in range(multiplicity):
            updated = defaultdict(int)
            for used, old in coefficients.items():
                for j, available in enumerate(count):
                    weight = products[left*width+j]
                    if weight and used[j] < available:
                        key = (*used[:j], used[j]+1, *used[j+1:])
                        updated[key] += old * weight
            coefficients = updated
    return coefficients.get(count, 0)


@cache
def local_traces(irrep, count):
    dim = len(count)
    trace = [prod(matrix[j*(dim+1)]**n for j, n in enumerate(count)) for matrix in MATRICES[irrep]]
    squared_trace = []
    for g, left in enumerate(MATRICES[irrep]):
        for right in MATRICES[irrep][:g+1]:
            products = tuple(a*b for a, b in zip(left, right, strict=True))
            squared_trace.append(right_assignments(count, products))
    return trace, squared_trace, multinomial(count)


MATRICES = overlaps()


def independent_cap(cell, dimension):
    counts = [tuple(cell[i] for i in labels) for labels in LABELS]
    parts = [local_traces(irrep, count) for irrep, count in enumerate(counts)]
    multiplicity = prod(part[2] for part in parts)
    normalization = prod(n**a for n, a in zip(NORMS, cell, strict=True))
    orbit = 1 if cell == exchanged(cell) else 2
    trace = Q(orbit * multiplicity * sum(map(prod, zip(*(p[0] for p in parts), strict=True))),
              24 * normalization)
    square = Q(orbit**2 * multiplicity * sum(map(prod, zip(PAIR_WEIGHTS, *(p[1] for p in parts), strict=True))),
               (24 * normalization)**2)
    if not 0 <= trace <= dimension or not trace**2 <= dimension * square or square > trace**2:
        raise ValueError("Invalid independently computed projector traces")
    grid = 2**20
    discriminant = (dimension-1) * (dimension*square - trace**2)
    value = grid**2 * discriminant
    root = isqrt(value.numerator // value.denominator)
    rounded = Q(root + (root**2 < value), grid)
    return trace, min(Q(1), trace, (trace+rounded)/dimension)


def verify(sites, expected):
    model = quotient(build_model(sites))
    ranks = {shape: rank(shape) for shape in model.groups}
    caps = []
    for cell, old_cap in zip(model.cells, model.caps, strict=True):
        trace, cap = independent_cap(cell, ranks[collapse(cell, 0)])
        if old_cap != trace:
            raise ValueError(f"Projection trace differs at {cell}")
        caps.append(cap)
    stats = {"strictly_tightened": sum(new < min(Q(1), old)
                                     for new, old in zip(caps, model.caps, strict=True)),
             "active_caps": sum(cap < 1 for cap in caps),
             "cap_sha256": sha256("\n".join(map(str, caps)).encode()).hexdigest()}
    if stats != expected:
        raise ValueError(f"Independent projection caps differ: {stats}")
    return {**stats, "verified_columns": len(caps)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("result", type=Path)
    args = parser.parse_args()
    saved = json.loads(args.result.read_text())
    print(json.dumps(verify(11, saved["projection_caps"]), indent=2))
