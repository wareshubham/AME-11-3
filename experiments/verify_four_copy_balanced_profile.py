"""Verify balanced and paired-swap Gram entries by direct small tensor matrices."""

from fractions import Fraction as Q
from itertools import permutations, product
from math import prod

from flint import fmpq_mat

from four_copy_balanced_profile import (
    GROUP_INDEX, INVERSE, count_observable_overlap, profile_observable_overlap, profile_observable_trace,
)
from four_copy_projection_overlap import IRREP_LABELS, LOCAL_MATRICES, NORMS
from verify_four_copy_projection_overlap import direct_projector


def rational(value):
    return Q(int(value.p), int(value.q))


def trace(matrix):
    return sum(rational(matrix[j,j]) for j in range(matrix.nrows()))


def direct_average(profile, word, projector):
    factors = tuple(rep for rep, number in enumerate(profile) for _ in range(number))
    dimensions = tuple(len(IRREP_LABELS[rep]) for rep in factors)
    states = tuple(product(*(range(dimension) for dimension in dimensions)))
    assignments = set(permutations(word))
    signed = [tuple(INVERSE[j] for j in selection) for selection in assignments]
    operators = [tuple(LOCAL_MATRICES[rep][label] for rep,label in zip(factors, selection, strict=True))
                 for selection in (*assignments, *signed)]
    matrix = []
    for left in states:
        denominator = len(operators)*prod(NORMS[IRREP_LABELS[rep][j]] for rep,j in zip(factors,left))
        row = []
        for right in states:
            indices = [a*d+b for a,b,d in zip(left,right,dimensions,strict=True)]
            numerator = sum(prod(block[i] for block,i in zip(op,indices,strict=True)) for op in operators)
            row.append(str(Q(numerator,denominator)))
        matrix.append(row)
    return projector * fmpq_mat(matrix) * projector


def main():
    c3 = GROUP_INDEX[(1,2,0,3)]
    c4 = GROUP_INDEX[(1,2,3,0)]
    observables = ((c3,0,0,INVERSE[c3]), (c4,0,INVERSE[c4],INVERSE[c4]))
    tested = 0
    for profile in ((1,2,1,0), (0,2,1,1)):
        entries, events = direct_projector(profile)
        projector = fmpq_mat([[str(value) for value in row] for row in entries])
        matrices = [direct_average(profile, word, projector) for word in observables]
        for word,matrix in zip(observables,matrices,strict=True):
            assert profile_observable_trace(profile,word) == trace(matrix)
            for cell,indices in events.items():
                direct = sum(rational(matrix[j,j]) for j in indices)
                assert count_observable_overlap(cell,word) == direct
                tested += 1
        for word,matrix in zip(observables,matrices,strict=True):
            for other,partner in zip(observables,matrices,strict=True):
                assert profile_observable_overlap(profile,word,other) == trace(matrix*partner)
    print(f"Verified eight moment Gram entries and {tested} paired-swap/moment entries by exact matrices.")


if __name__ == "__main__":
    main()
