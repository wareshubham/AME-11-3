"""Verify balanced and paired-swap Gram entries by direct small tensor matrices."""

from fractions import Fraction as Q
from itertools import permutations, product
from math import prod

from flint import fmpq_mat

from four_copy_balanced_profile import (
    CHARACTERS, GROUP_INDEX, INVERSE, PRODUCT, count_observable_overlap, profile_observable_overlap,
    profile_observable_trace,
)
from four_copy_outer_fourth import outer_fourth_cell
from four_copy_pair_exchange import exchanged, quotient, representative
from four_copy_paired_swaps import build_model, twice_matrix_coefficients
from four_copy_postselection import evaluate, negative_direction
from four_copy_projection_overlap import IRREP_LABELS, LOCAL_MATRICES, NORMS
from four_copy_shared_profile import (
    BALANCED_LABELS, BALANCED_WORDS, balanced_conditions, balanced_mass, profile_mass, shared_profile,
)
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


def check_shared_block(profile, projector, events, observables, matrices):
    cells = tuple(cell for cell in events if representative(cell) == cell
                  and sum(projector[j,j] for j in events[cell]))
    signs = [sorted(set(events[cell]) | set(events[exchanged(cell)])) for cell in cells]
    words = (*observables, (0,) * sum(profile))
    labels = tuple(range(len(words)))
    block = shared_profile(profile, cells, words, labels)
    operators = [*matrices, projector]
    effect_traces = tuple(sum(rational(projector[j,j]) for j in indices) for indices in signs)
    assert block.traces == effect_traces + tuple(trace(matrix) for matrix in operators)
    for i, indices in enumerate(signs):
        for j, other in enumerate(signs):
            expected = sum(rational(projector[a,b] * projector[b,a]) for a in indices for b in other)
            assert block.gram[i][j] == expected
        for j, matrix in enumerate(operators, len(cells)):
            assert block.gram[i][j] == sum(rational(matrix[a,a]) for a in indices)
    for i, left in enumerate(operators, len(cells)):
        for j, right in enumerate(operators, len(cells)):
            assert block.gram[i][j] == trace(left * right)

    mass = Q(13, 17)
    values = {profile_mass(profile): mass}
    values.update((key, mass * value / block.rank)
                  for key, value in zip(block.observables, block.traces, strict=True))
    assert block.separate(values) is None
    identity = balanced_mass(profile, labels[-1])
    values[identity] += Q(1, 1000)
    cut = block.separate(values)
    assert cut is not None and evaluate(cut, values) > cut.rhs


def check_scalar_blocks():
    profile = (11, 0, 0, 0)
    blocks, bounds = balanced_conditions((profile,))
    for small_fourth, outer_fourth in ((Q(2, 9), Q(2, 9)), (Q(5, 18), Q(13, 54))):
        values = {profile_mass(profile): Q(1), balanced_mass(profile, (3, 1)): Q(2, 177147),
                  balanced_mass(profile, (4, 1)): 729*small_fourth/243**4,
                  balanced_mass(profile, (4, 5)): outer_fourth/243**2}
        assert all(negative_direction(block, values) is None for block in blocks.values())
        assert all(evaluate(row, values) <= row.rhs for row in bounds)
    values[balanced_mass(profile, (4, 5))] = Q(0)
    assert negative_direction(blocks[5, "hankel"], values) is not None
    assert evaluate(bounds[0], values) > bounds[0].rhs


def check_eleven_site_rank_one_block():
    model = quotient(build_model(11))
    profile = (9, 2, 0, 0)
    cells = tuple(model.cells[i] for i in model.groups[profile])
    block = shared_profile(profile, cells)
    assert block.rank == 1
    expected = []
    for word in BALANCED_WORDS:
        # The two nontrivial factors have one invariant maximally entangled vector.
        total = sum(CHARACTERS[1][PRODUCT[INVERSE[a]][b]] for i, a in enumerate(word)
                    for j, b in enumerate(word) if i != j)
        expected.append(Q(total, 3 * 11 * 10))
    assert block.traces[-3:] == tuple(expected)
    assert sorted(block.traces[:len(cells)]) == [Q(1, 3), Q(2, 3)]
    assert block.gram == tuple(tuple(a*b for b in block.traces) for a in block.traces)
    pivots, dependent = block.affine_elimination()
    assert pivots == (0,)
    assert dependent == {i: {0: value / block.traces[0]} for i, value in enumerate(block.traces) if i}


def check_outer_fourth_identity():
    cycle = GROUP_INDEX[(2, 3, 1, 0)]
    assert twice_matrix_coefficients()[cycle] == (2, -2, 0, 0, 2, -2, 2, 0, 0)
    model = quotient(build_model(11))
    for profile in ((9, 2, 0, 0), (4, 1, 2, 4)):
        cells = tuple(model.cells[i] for i in model.groups[profile])
        block = shared_profile(profile, cells)
        coefficients = [outer_fourth_cell(cell) for cell in cells]
        assert block.traces[-1] == sum(a*b for a,b in zip(coefficients, block.traces[:len(cells)], strict=True))
        for row in block.gram:
            assert row[-1] == sum(a*b for a,b in zip(coefficients, row[:len(cells)], strict=True))
        reduced = shared_profile(profile, cells, BALANCED_WORDS[:2], BALANCED_LABELS[:2])
        assert reduced.traces == block.traces[:-1]
        assert reduced.gram == tuple(row[:-1] for row in block.gram[:-1])
        values = {profile_mass(profile): Q(1)}
        values.update((key, trace / block.rank)
                      for key, trace in zip(block.observables, block.traces, strict=True))
        original, original_bounds = balanced_conditions((profile,))
        substituted, substituted_bounds = balanced_conditions((profile,), outer_effects={profile: cells})
        for key, matrix in original.items():
            for left, right in zip(matrix, substituted[key], strict=True):
                for a, b in zip(left, right, strict=True):
                    assert evaluate(a, values) - a.rhs == evaluate(b, values) - b.rhs
        for row in substituted_bounds:
            original_row = next(a for a in original_bounds if (a.family, a.label) == (row.family, row.label))
            assert evaluate(row, values) - row.rhs == evaluate(original_row, values) - original_row.rhs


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
        check_shared_block(profile, projector, events, observables, matrices)
    check_scalar_blocks()
    check_eleven_site_rank_one_block()
    check_outer_fourth_identity()
    print(f"Verified eight moment Gram entries and {tested} paired-swap/moment entries by exact matrices.")
    print("Verified two complete exchange-orbit blocks, the eleven-site rank-one block, exact cuts and both scalar controls.")
    print("Verified the outer fourth-moment formula against two eleven-site effect/word Grams.")


if __name__ == "__main__":
    main()
