"""Joint label-count and swap-shape budget for the refined realignment bounds."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb

from three_copy_factorization import multinomial
from three_copy_relaxation import compositions


def compatible_counts(ss, aa, sa, ass):
    """Reachable trivial and adjoint counts for a fixed pair of swap patterns."""
    # SS has all three labels, AA has trivial and adjoint, and each off-diagonal
    # block has adjoint and other labels.
    return sorted({
        (trivial_ss + trivial_aa, adjoint_ss + aa - trivial_aa + off_adjoint)
        for trivial_ss in range(ss + 1)
        for adjoint_ss, trivial_aa, off_adjoint in product(
            range(ss - trivial_ss + 1), range(aa + 1), range(sa + ass + 1),
        )
    })


def verify_budget(rows, n, shapes, allowed, lower):
    probabilities = {}
    for ss, aa, sa, ass, a, b, weight in rows:
        key = ((ss, aa, sa, ass), a, b)
        probability = Fraction(weight)
        if key not in allowed or key in probabilities or probability < 0:
            raise ValueError("Invalid joint probability entry")
        probabilities[key] = probability
    if any(probabilities.get(key, 0) < value for key, value in lower.items()):
        raise ValueError("A joint label/swap count violates its refined realignment budget")
    if any(probabilities.get((shape, n, 0), 0) != lower.get((shape, n, 0), 0) for shape in shapes):
        raise ValueError("A joint all-trivial count is not fixed to its X2 block weight")
    shape_sums, coarse_sums = defaultdict(Fraction), defaultdict(Fraction)
    for (shape, a, b), probability in probabilities.items():
        shape_sums[shape] += probability
        coarse_sums[a, b, n - a - b] += probability
    if dict(shape_sums) != shapes:
        raise ValueError("A joint budget fails its exact swap marginals")
    for i in range(6):
        for j in range(6 - i):
            for k in range(6 - i - j):
                moment = sum(p * comb(a, i) * comb(b, j) * comb(c, k)
                             for (a, b, c), p in coarse_sums.items())
                target = (multinomial((i, j, k, n - i - j - k)) * Fraction(2, 81)**i
                          * Fraction(32, 81)**j * Fraction(47, 81)**k)
                if moment != target:
                    raise ValueError("A joint budget fails an exact coarse isotypic moment")


def recover_budget(n, shapes, allowed, lower):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    from sympy import Matrix

    cells = [cell for cell in allowed if cell[1] != n]
    shape_index = {shape: i for i, shape in enumerate(shapes)}
    moments = [(i, j) for i in range(6) for j in range(6 - i)]
    n_shapes = len(shapes)
    conditional_lower = {key: value / shapes[key[0]] for key, value in lower.items() if value}
    target = [1] * n_shapes + [comb(n, i) * comb(n - i, j) * Fraction(2, 81)**i * Fraction(32, 81)**j
                               for i, j in moments]
    target = list(map(Fraction, target))

    def column(key):
        shape, a, b = key
        yield shape_index[shape], Fraction(1)
        for index, (i, j) in enumerate(moments):
            if i <= a and j <= b:
                yield n_shapes + index, shapes[shape] * comb(a, i) * comb(b, j)

    for key, value in conditional_lower.items():
        for i, coefficient in column(key):
            target[i] -= value * coefficient
    row_indices, col_indices, entries = [], [], []
    scales = [1] * n_shapes + [float(comb(n, i) * comb(n - i, j)
                                     * Fraction(2, 81)**i * Fraction(32, 81)**j)
                               for i, j in moments]
    for j, key in enumerate(cells):
        for i, value in column(key):
            row_indices.append(i)
            col_indices.append(j)
            entries.append(float(value) / scales[i])
    numeric = coo_matrix((entries, (row_indices, col_indices)), shape=(len(target), len(cells))).tocsr()
    approximate = linprog(np.zeros(len(cells)), A_eq=numeric, b_eq=np.asarray(target, dtype=float) / scales,
                          bounds=(0, None), method="highs-ds",
                          options={"time_limit": 25.0, "primal_feasibility_tolerance": 1e-10,
                                   "dual_feasibility_tolerance": 1e-10})
    if not approximate.success:
        return None
    basis = [key for key, value in zip(cells, approximate.x) if value > 0]
    coefficients = [dict(column(key)) for key in basis]
    exact = Matrix([[col.get(i, 0) for col in coefficients] for i in range(len(target))])
    try:
        weights, parameters = exact.gauss_jordan_solve(Matrix(target))
    except ValueError:
        return None
    if parameters.rows or any(w < 0 for w in weights):
        return None
    probabilities = dict(lower)
    for key, value in zip(basis, weights):
        probabilities[key] = probabilities.get(key, 0) + Fraction(value) * shapes[key[0]]
    return [[*shape, a, b, str(weight)] for (shape, a, b), weight in sorted(probabilities.items()) if weight]


def joint_budget(n, swap_probabilities, by_label_count, previous_rows):
    shapes = {}
    for shape in compositions(n):
        _, aa, sa, ass = shape
        capacity = swap_probabilities[aa + sa] * swap_probabilities[aa + ass]
        if capacity:
            shapes[shape] = multinomial(shape) * capacity
    if sum(shapes.values()) != 1:
        raise ValueError("Joint swap-shape law does not sum to one")
    lower = {key: per_word * multinomial(key[0]) for key, per_word in by_label_count.items()}
    allowed = [(shape, a, b) for shape in shapes for a, b in compatible_counts(*shape)]
    if not set(lower).issubset(allowed):
        raise ValueError("A refined demand lies outside the allowed joint shapes")
    rows = previous_rows if previous_rows is not None else recover_budget(n, shapes, allowed, lower)
    report = {"status": "inconclusive", "positive_swap_shapes": len(shapes), "joint_cells": len(allowed)}
    if rows is not None:
        verify_budget(rows, n, shapes, set(allowed), lower)
        report.update(status="exact_feasible", exact_moment_checks=56, probabilities=rows)
    return report
