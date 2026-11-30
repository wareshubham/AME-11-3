"""Verify the harmonic count model on an exact four-qutrit AME tensor."""

from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product

import numpy as np

from four_copy_harmonic import audit, orbit_terms, terms, test_model
from four_copy_pair_exchange import AntisymmetricReferenceModel, collect_masses, quotient
from four_copy_paired_swaps import OUTCOMES, PAIRINGS, build_model, verify_weights


PERMUTATIONS = tuple(permutations(range(4)))
IDENTITY, LEFT, RIGHT, BOTH = PERMUTATIONS[0], (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2)


def mod_three_rank(rows):
    rank = 0
    for column in range(8):
        pivot = next((i for i in range(rank, 8) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        basis = rows[rank]
        for i in range(rank+1, 8):
            row = rows[i]
            scale = row[column] * basis[column]
            if scale:
                rows[i] = [(value-scale*entry) % 3 for value, entry in zip(row, basis, strict=True)]
        rank += 1
    return rank


def fixed_copy_numerator(second, third, fourth):
    # Ket copy i has codeword (a_i, b_i, a_i+b_i, a_i+2b_i). In the
    # first site the bra permutation is the identity by copy renumbering.
    # The third and fourth sites must obey those same code relations.
    equations = []
    for permutation, slope in ((third, 1), (fourth, 2)):
        for bra, ket in enumerate(permutation):
            row = [0] * 8
            row[ket] += 1
            row[bra] -= 1
            row[ket+4] += slope
            row[second[bra]+4] -= slope
            equations.append([value % 3 for value in row])
    return 3**(8-mod_three_rank(equations))


def character(permutation):
    standard = sum(i == j for i, j in enumerate(permutation)) - 1
    pairing = sum(
        tuple(sorted(tuple(sorted(permutation[i] for i in pair)) for pair in labels)) == labels
        for labels in PAIRINGS
    ) - 1
    sign = (-1)**sum(permutation[i] > permutation[j] for i in range(4) for j in range(i+1, 4))
    return 1, standard, pairing, sign*standard


def outcome_numerators():
    rows = []
    for irrep, sign, _, _ in OUTCOMES:
        left = -1 if sign in (1, 3) else 1
        right = -1 if sign in (2, 3) else 1
        permutation_weights = zip((IDENTITY, LEFT, RIGHT, BOTH), (1, left, right, left*right))
        weighted_permutations = tuple(permutation_weights)
        rows.append([
            (1, 3, 2, 3)[irrep] * sum(
                weight * character(tuple(p[j] for j in swap))[irrep]
                for swap, weight in weighted_permutations
            )
            for p in PERMUTATIONS
        ])
    return np.asarray(rows, dtype=np.int64)


def ame4_count_law():
    lookup = {p: i for i, p in enumerate(PERMUTATIONS)}
    fixed = np.asarray([fixed_copy_numerator(*p) for p in product(PERMUTATIONS, repeat=3)],
                       dtype=np.int64).reshape((24,)*3)
    contractions = []
    for first in PERMUTATIONS:
        inverse = tuple(first.index(i) for i in range(4))
        action = [lookup[tuple(p[i] for i in inverse)] for p in PERMUTATIONS]
        contractions.append(fixed[np.ix_(action, action, action)])
    numbers = np.stack(contractions)
    coefficients = outcome_numerators()
    # At worst a contraction numerator is 9^4 and the projector
    # coefficients have magnitude at most 36. Every integer accumulation
    # is bounded by 9^4 * (24 * 36)^4, within the signed 64-bit range.
    for _ in range(4):
        numbers = np.tensordot(numbers, coefficients.T, axes=(0, 0))
    probabilities = defaultdict(Fraction)
    for word, value in np.ndenumerate(numbers):
        if value:
            count = tuple(word.count(i) for i in range(9))
            probabilities[count] += Fraction(int(value), 96**4 * 9**4)
    return probabilities


def main():
    masses = ame4_count_law()
    model = build_model(4)
    verify_weights(AntisymmetricReferenceModel(model), masses)
    equalities, bounds, blocks = test_model(4, 2, Fraction(1, 9), flat=True)
    result = audit(masses, equalities, bounds, blocks, terms=terms)
    if result != {"linear": {}, "covariance": []}:
        raise ValueError(f"Uncompressed four-qutrit AME audit failed: {result}")
    combined = collect_masses(masses)
    verify_weights(AntisymmetricReferenceModel(quotient(model)), combined)
    equalities, bounds, blocks = test_model(4, 2, Fraction(1, 9), pair_exchange=True, flat=True)
    result = audit(combined, equalities, bounds, blocks, terms=orbit_terms)
    if result != {"linear": {}, "covariance": []}:
        raise ValueError(f"Compressed four-qutrit AME audit failed: {result}")
    print(f"Exact four-qutrit control verified {len(masses)} cells and {len(blocks)} covariance blocks.")


if __name__ == "__main__":
    main()
