"""Exact linear matrix constraints for a common balanced and paired-swap law."""

from dataclasses import dataclass
from fractions import Fraction as Q

from four_copy_balanced_profile import (
    GROUP_INDEX, INVERSE, count_observable_overlap, profile_observable_overlap, profile_observable_trace,
)
from four_copy_outer_fourth import outer_fourth_cell
from four_copy_pair_exchange import exchanged, representative
from four_copy_paired_swaps import collapse
from four_copy_postselection import Row, covariance_cut, negative_direction
from four_copy_projection_overlap import invariant_rank, projection_overlap


BALANCED_LABELS = ((3, 1), (4, 1), (4, 5))


def balanced_word(order, left):
    cycle = tuple(range(1, order)) + (0,) + tuple(range(order, 4))
    forward = GROUP_INDEX[cycle]
    return (forward,) * left + (INVERSE[forward],) * 5 + (0,) * (6 - left)


BALANCED_WORDS = tuple(balanced_word(*label) for label in BALANCED_LABELS)


def joint_cell_mass(cell):
    return ("paired_swap_orbit", cell)


def profile_mass(profile):
    return ("profile_mass", profile)


def balanced_mass(profile, label):
    return ("balanced_trace", profile, label)


@dataclass(frozen=True)
class SharedProfile:
    profile: tuple
    rank: int
    observables: tuple
    traces: tuple
    gram: tuple

    def matrix(self):
        mass = profile_mass(self.profile)
        top = [Row("shared_profile", (), {mass: Q(1)}, Q(0))]
        top += [Row("shared_profile", (), {mass: -trace / self.rank, key: Q(1)}, Q(0))
                for key, trace in zip(self.observables, self.traces, strict=True)]
        factor = 1 - Q(1, self.rank)
        matrix = [top]
        for i, (trace, gram_row) in enumerate(zip(self.traces, self.gram, strict=True)):
            centered = [factor * (entry - trace * other_trace / self.rank)
                        for entry, other_trace in zip(gram_row, self.traces, strict=True)]
            matrix.append([top[i + 1], *(Row("shared_profile", (), {mass: value}, Q(0))
                                         for value in centered)])
        return matrix

    def separate(self, values):
        matrix = self.matrix()
        direction = negative_direction(matrix, values)
        if direction is not None:
            row = covariance_cut(self.profile, matrix, direction)
            return Row("shared_profile_cut", row.label, row.coefficients, row.rhs)
        return None

    def affine_elimination(self):
        """Find exact dependence relations in the given observable order."""
        from flint import fmpq_mat

        matrix = fmpq_mat([[str(value) for value in row] for row in self.gram])
        reduced, rank = matrix.rref()
        width = len(self.observables)
        pivot_columns = []
        cursor = 0
        for i in range(rank):
            cursor = next(j for j in range(cursor, width) if reduced[i, j])
            pivot_columns.append(cursor)
            cursor += 1
        dependent = {}
        for column in range(width):
            if column in pivot_columns:
                continue
            coefficients = {}
            for i, pivot in enumerate(pivot_columns):
                entry = reduced[i, column]
                if entry:
                    coefficients[pivot] = Q(int(entry.p), int(entry.q))
            dependent[column] = coefficients
        return tuple(pivot_columns), dependent


def shared_profile(profile, cells, words=BALANCED_WORDS, labels=BALANCED_LABELS):
    """Build an exact block for all nonzero exchange-orbit effects in a profile."""
    cells = tuple(cells)
    if len(set(cells)) != len(cells) or any(
        collapse(cell, 0) != profile or representative(cell) != cell for cell in cells
    ):
        raise ValueError("Malformed paired-swap orbit list")
    rank = invariant_rank(profile)
    if rank <= 0:
        raise ValueError("An active profile must have positive invariant rank")
    orbit_sizes = [1 if exchanged(cell) == cell else 2 for cell in cells]
    effect_gram = [[Q(0) for _ in cells] for _ in cells]
    for i, cell in enumerate(cells):
        for j in range(i + 1):
            entry = orbit_sizes[i] * orbit_sizes[j] * projection_overlap(cell, cells[j])
            effect_gram[i][j] = effect_gram[j][i] = entry
    traces = tuple(sum(row, Q(0)) for row in effect_gram)
    if sum(traces) != rank:
        raise ValueError("The paired-swap orbit effects do not resolve the invariant projector")
    word_traces = tuple(profile_observable_trace(profile, word) for word in words)
    crossed = [[size * count_observable_overlap(cell, word) for word in words]
               for cell, size in zip(cells, orbit_sizes, strict=True)]
    if any(sum(row[j] for row in crossed) != trace for j, trace in enumerate(word_traces)):
        raise ValueError("The mixed Gram entries do not sum to the word trace")
    word_gram = [[Q(0) for _ in words] for _ in words]
    for i, word in enumerate(words):
        for j in range(i + 1):
            entry = profile_observable_overlap(profile, word, words[j])
            word_gram[i][j] = word_gram[j][i] = entry
    gram = [(*row, *cross) for row, cross in zip(effect_gram, crossed, strict=True)]
    gram += [(*(row[j] for row in crossed), *word_gram[j]) for j in range(len(words))]
    variables = [joint_cell_mass(cell) for cell in cells]
    variables += [balanced_mass(profile, label) for label, _ in zip(labels, words, strict=True)]
    return SharedProfile(profile, rank, tuple(variables), traces + word_traces, tuple(gram))


def balanced_conditions(profiles, *, outer_effects=None):
    """Return both cut moment matrices and the rational cross-cut inequality."""
    outer = 243
    profiles = tuple(profiles)
    if outer_effects is None:
        outer_terms = {balanced_mass(profile, (4, 5)): Q(1) for profile in profiles}
    else:
        if set(outer_effects) != set(profiles):
            raise ValueError("The outer fourth substitution requires every modeled profile")
        outer_terms = {joint_cell_mass(cell): outer_fourth_cell(cell)
                       for profile in profiles for cell in outer_effects[profile]}
    outer_fourth = {key: outer**2 * value for key, value in outer_terms.items()}
    blocks = {}
    for left, dimension in ((1, 3 * outer), (5, outer**2)):
        moments = [{} for _ in range(5)]
        constants = (Q(1), Q(outer, dimension), Q(1, 3), Q(0), Q(0))
        for order, label in ((3, (3, 1)), (4, (4, left))):
            moments[order] = {balanced_mass(profile, label): Q(outer**order, dimension)
                              for profile in profiles}
        if left == 5:
            moments[4] = outer_fourth

        def entry(terms):
            coefficients = {}
            for order, sign in terms:
                for key, value in moments[order].items():
                    coefficients[key] = coefficients.get(key, Q(0)) + sign * value
            rhs = -sum(sign * constants[order] for order, sign in terms)
            return Row("balanced_moment", (left,), coefficients, rhs)

        for label, size, polynomial in (
            ("hankel", 3, ((0, 1),)),
            ("one_plus", 2, ((0, 1), (1, 1))),
            ("one_minus", 2, ((0, 1), (1, -1))),
            ("one_minus_square", 2, ((0, 1), (2, -1))),
        ):
            blocks[left, label] = [[entry(tuple((i + j + degree, sign) for degree, sign in polynomial))
                                   for j in range(size)] for i in range(size)]
    small_cubic = {balanced_mass(profile, (3, 1)): -72 * outer**2 for profile in profiles}
    bounds = [
        Row("balanced_outer_fourth_lower", (), {key: -value for key, value in outer_fourth.items()}, -Q(1, 6)),
        Row("balanced_cross_cut_upper", (), outer_fourth | small_cubic, Q(1, 6)),
    ]
    labels = BALANCED_LABELS if outer_effects is None else BALANCED_LABELS[:2]
    for profile in profiles:
        for label in labels:
            for sign in (-1, 1):
                coefficients = {balanced_mass(profile, label): Q(sign), profile_mass(profile): -Q(1)}
                bounds.append(Row("balanced_profile_cap", (profile, label, sign), coefficients, Q(0)))
    return blocks, bounds
