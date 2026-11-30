"""Exact Hilbert–Schmidt overlaps of copy-invariant paired-swap events."""

from copy import copy
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import permutations
from math import isqrt, prod

from four_copy_pair_exchange import exchanged
from four_copy_paired_swaps import OUTCOMES, PAIRINGS, collapse, multinomial
from three_copy_fine_budget import subcounts


IRREP_LABELS = tuple(tuple(i for i, out in enumerate(OUTCOMES) if out[0] == irrep) for irrep in range(4))
NORMS = tuple(sum(value**2 for value in out[3]) for out in OUTCOMES)
GROUP = tuple(permutations(range(4)))


def local_matrix(permutation, irrep):
    label = IRREP_LABELS[irrep]
    if irrep == 2:
        action = [
            PAIRINGS.index(tuple(sorted(tuple(sorted(permutation[i] for i in pair)) for pair in pairing)))
            for pairing in PAIRINGS
        ]
    else:
        action = (0,) if irrep == 0 else permutation
    sign = (-1)**sum(permutation[i] > permutation[j] for i in range(4) for j in range(i+1, 4))
    phase = sign if irrep == 3 else 1
    vectors = [OUTCOMES[i][3] for i in label]
    return tuple(phase * sum(left[j] * right[i] for i, j in enumerate(action))
                 for left in vectors for right in vectors)


LOCAL_MATRICES = tuple(tuple(local_matrix(p, irrep) for p in GROUP) for irrep in range(4))


def invariant_rank(irrep_counts):
    characters = []
    for group in range(len(GROUP)):
        traces = []
        for label, matrices in zip(IRREP_LABELS, LOCAL_MATRICES, strict=True):
            matrix = matrices[group]
            traces.append(sum(Q(matrix[j*(len(label)+1)], NORMS[i]) for j, i in enumerate(label)))
        characters.append(prod(trace**count for trace, count in zip(traces, irrep_counts, strict=True)))
    rank = sum(characters) / len(GROUP)
    if rank.denominator != 1 or rank < 0:
        raise ValueError("Invalid copy-invariant dimension")
    return int(rank)


def tables(left, right):
    if len(left) == 1:
        yield right
        return
    for first, _ in subcounts(right, left[0]):
        remaining = tuple(b-a for a, b in zip(first, right, strict=True))
        for rest in tables(left[1:], remaining):
            yield first + rest


@cache
def local_overlaps(irrep, left, right):
    weighted_tables = [(multinomial(table), [(i, n) for i, n in enumerate(table) if n])
                       for table in tables(left, right)]
    matrices = LOCAL_MATRICES[irrep]
    values = []
    for g, x in enumerate(matrices):
        for h in range(g+1):
            products = tuple(a*b for a, b in zip(x, matrices[h], strict=True))
            values.append(sum(weight * prod(products[i]**n for i, n in entries)
                              for weight, entries in weighted_tables))
    return tuple(values)


def projection_overlap(left, right):
    """Trace of the product of two compressed count projectors of one irrep word."""
    if collapse(left, 0) != collapse(right, 0):
        raise ValueError("Event overlaps require a common irrep word")
    components = [
        local_overlaps(j, tuple(left[i] for i in indices), tuple(right[i] for i in indices))
        for j, indices in enumerate(IRREP_LABELS)
    ]
    numerator = 0
    pair = 0
    for g in range(len(GROUP)):
        for h in range(g+1):
            numerator += (1 if g == h else 2) * prod(values[pair] for values in components)
            pair += 1
    denominator = len(GROUP)**2 * prod(n**(a+b) for n, a, b in zip(NORMS, left, right, strict=True))
    return Q(numerator, denominator)


def projection_cap(trace, squared_trace, rank, denominator=2**20):
    """Rational upper bound for the greatest eigenvalue from the first two traces."""
    if rank <= 0 or denominator <= 0 or not 0 <= trace <= rank:
        raise ValueError("Invalid compressed projection parameters")
    if rank == 1:
        if squared_trace != trace**2:
            raise ValueError("Inconsistent rank-one overlap")
        return min(Q(1), trace)
    discriminant = (rank - 1) * (rank*squared_trace - trace**2)
    if discriminant < 0 or not 0 <= squared_trace <= trace**2:
        raise ValueError("Invalid compressed projection trace")
    scaled = discriminant * denominator**2
    ceiling = -(-scaled.numerator // scaled.denominator)
    rounded_root = Q(isqrt(ceiling-1) + 1, denominator) if ceiling else Q(0)
    return min(Q(1), trace, (trace + rounded_root) / rank)


def strengthen_projection_caps(model):
    """Bound each pair-exchange orbit as one compressed event."""
    ranks = {shape: invariant_rank(shape) for shape in model.groups}
    caps = []
    for cell, old_cap in zip(model.cells, model.caps, strict=True):
        rank = ranks[collapse(cell, 0)]
        if rank == 1:
            caps.append(min(Q(1), old_cap))
            continue
        orbit_size = 1 if exchanged(cell) == cell else 2
        # Common pair exchange acts as identity on the invariant space.
        squared_trace = orbit_size**2 * projection_overlap(cell, cell)
        caps.append(projection_cap(old_cap, squared_trace, rank))
    strengthened = copy(model)
    strengthened.caps = caps
    stats = {"strictly_tightened": sum(new < min(Q(1), old)
                                     for new, old in zip(caps, model.caps, strict=True)),
             "active_caps": sum(cap < 1 for cap in caps),
             "cap_sha256": sha256("\n".join(map(str, caps)).encode()).hexdigest()}
    return strengthened, stats
