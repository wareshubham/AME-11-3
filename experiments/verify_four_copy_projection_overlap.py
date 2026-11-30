"""Verify count-projector overlaps by direct exact matrices on four qutrits."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod

from four_copy_pair_exchange import collect_masses, exchanged, quotient
from four_copy_paired_swaps import build_model, collapse, verify_weights
from four_copy_projection_overlap import (
    GROUP, IRREP_LABELS, LOCAL_MATRICES, NORMS, invariant_rank, projection_cap, projection_overlap,
    strengthen_projection_caps,
)
from verify_four_copy_ame4 import ame4_count_law


def direct_projector(irrep_counts):
    irreps = [irrep for irrep, count in enumerate(irrep_counts) for _ in range(count)]
    local_dimensions = [len(IRREP_LABELS[irrep]) for irrep in irreps]
    words = list(product(*(range(dimension) for dimension in local_dimensions)))
    counts = defaultdict(list)
    denominators = []
    for i, word in enumerate(words):
        outcomes = [IRREP_LABELS[irrep][entry] for irrep, entry in zip(irreps, word, strict=True)]
        counts[tuple(outcomes.count(label) for label in range(9))].append(i)
        denominators.append(24 * prod(NORMS[label] for label in outcomes))
    terms = [tuple(LOCAL_MATRICES[irrep][g] for irrep in irreps) for g in range(len(GROUP))]
    projector = []
    for i, left in enumerate(words):
        row = []
        for right in words:
            offsets = [a*d+b for a, b, d in zip(left, right, local_dimensions, strict=True)]
            numerator = sum(prod(matrix[index] for matrix, index in zip(matrices, offsets, strict=True))
                            for matrices in terms)
            row.append(Q(numerator, denominators[i]))
        projector.append(row)
    return projector, counts


def main():
    law = ame4_count_law()
    model = build_model(4)
    pair_count = tighter = 0
    for irreps, cells in model.groups.items():
        projector, events = direct_projector(irreps)
        rank = invariant_rank(irreps)
        assert rank == sum(row[i] for i, row in enumerate(projector))
        group_mass = sum(law.get(model.cells[i], 0) for i in cells)
        for i, j in combinations_with_replacement(cells, 2):
            left, right = model.cells[i], model.cells[j]
            expected = sum(projector[a][b]*projector[b][a] for a in events[left] for b in events[right])
            assert expected == projection_overlap(left, right)
            pair_count += 1
            if i == j:
                trace = sum(projector[a][a] for a in events[left])
                assert trace == model.caps[i]
                cap = projection_cap(trace, expected, rank)
                assert law.get(left, 0) <= cap * group_mass
                tighter += cap < min(1, trace)
    assert all(collapse(count, 0) in model.groups for count in law)
    assert tighter > 0
    orbits, stats = strengthen_projection_caps(quotient(model))
    for cell in orbits.cells:
        assert projection_overlap(cell, exchanged(cell)) == projection_overlap(cell, cell)
    verify_weights(orbits, collect_masses(law))
    print(f"Verified {pair_count} event overlaps and {tighter} strictly improved caps on the AME(4,3) control.")
    print(f"Verified {stats['strictly_tightened']} tightened pair-exchange orbit caps.")


if __name__ == "__main__":
    main()
