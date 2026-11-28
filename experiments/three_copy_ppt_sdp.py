"""Symmetry-reduced SDP for the full three-copy PPT relaxation."""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache

import json
from math import comb, factorial, prod, sqrt
from pathlib import Path

import numpy as np

from three_copy_coherences import equations, marginal_counts
from three_copy_ppt_blocks import INTEGER_TRANSFORM
from three_copy_ppt_pricing import full_pair_types
from three_copy_relaxation import N


def signed_orbits():
    """A variable per signed orbit under transposition and row/column flips."""
    lookup = {}
    representatives = []
    for node in full_pair_types():
        if node in lookup:
            continue
        t, a, p, q, r, s = node
        parity = (-1)**a
        members = {}
        for flipped_left in (False, True):
            for flipped_right in (False, True):
                counts = (p, q, r, s)
                if flipped_left:
                    counts = (counts[2], counts[3], counts[0], counts[1])
                if flipped_right:
                    counts = (counts[1], counts[0], counts[3], counts[2])
                sign = parity ** (flipped_left + flipped_right)
                c, d, e, f = counts
                for member in ((t, a, c, d, e, f), (t, a, c, e, d, f)):
                    if member in members and members[member] != sign:
                        members[member] = 0
                    else:
                        members[member] = sign
        if 0 in members.values():
            lookup.update((member, (0, 0)) for member in members)
        else:
            index = len(representatives)
            representatives.append(node)
            assert members[node] == 1
            lookup.update((member, (index, sign)) for member, sign in members.items())
    return representatives, lookup


def transpose_rows(lookup):
    @lru_cache(maxsize=None)
    def polynomial(source):
        if not any(source):
            return {(0, 0, 0, 0, 0, 0): 1}
        label = next(i for i, count in enumerate(source) if count)
        predecessor = list(source)
        predecessor[label] -= 1
        result = defaultdict(int)
        for powers, value in polynomial(tuple(predecessor)).items():
            if value:
                for i, table in enumerate(INTEGER_TRANSFORM):
                    if table[label]:
                        shifted = list(powers)
                        shifted[i] += 1
                        result[tuple(shifted)] += value * table[label]
        return result

    rows = defaultdict(lambda: defaultdict(int))
    for counts, (index, sign) in lookup.items():
        if not sign:
            continue
        for powers, value in polynomial(counts).items():
            _, a, _, pm, mp, mm = powers
            if value and (a + pm + mm) % 2 == 0 and (a + mp + mm) % 2 == 0:
                rows[powers][index] += value * sign
    polynomial.cache_clear()
    # A common positive denominator 120**N * N! is irrelevant for PSD.
    for powers, row in rows.items():
        factor = (-3)**((powers[3] + powers[4]) // 2) * prod(factorial(x) for x in powers)
        rows[powers] = {index: factor * value for index, value in row.items() if value}
    return rows


def original_rows(lookup):
    # A common positive denominator N! is irrelevant for PSD.
    return {counts: {i: sign * prod(factorial(x) for x in counts)}
            for counts, (i, sign) in lookup.items() if sign}


def equalities(lookup, size):
    targets = equations()[1]
    matrix = [[0] * size for _ in targets]
    for counts, (index, sign) in lookup.items():
        if sign:
            for row, value in zip(matrix, marginal_counts(counts)):
                row[index] += sign * value
    return matrix, targets


@lru_cache(maxsize=None)
def dicke_counts(m, singlets, k, l):
    """Signed counts of ordered bra/ket words of two unnormalized spin vectors."""
    terms = defaultdict(int)
    for pp in range(max(0, k + l - m), min(k, l) + 1):
        pm, mp, mm = k - pp, l - pp, m - k - l + pp
        multiplicity = factorial(m) // prod(factorial(x) for x in (pp, pm, mp, mm))
        for flips in range(singlets + 1):
            pairs = (pp + singlets - flips, pm + flips, mp + flips, mm + singlets - flips)
            terms[pairs] += multiplicity * comb(singlets, flips) * (-1)**flips
    # 2**singlets is a common positive factor for this whole block.
    return tuple(terms.items())


def active_dicke_vectors(a, j, m, transpose, r):
    if transpose:
        return [((k, 1),) for k in range(m + 1) if (a + j + m - k) % 2 == 0]
    result = []
    parity = (-1)**(a + j)
    for k in range(m // 2 + 1):
        if (2 * k - m) % 3:
            continue
        if 2 * k == m:
            if parity == 1:
                result.append(((k, 1),))
        else:
            result.append(((k, 1), (m - k, parity)))
    return result


def spin_blocks(rows, transpose):
    for r in range(N + 1):
        for a in range(N - r + 1):
            t = N - a - r
            for j in range(r // 2 + 1):
                m = r - 2 * j
                basis = active_dicke_vectors(a, j, m, transpose, r)
                if not basis:
                    continue
                upper = []
                for l in range(len(basis)):
                    for k in range(l + 1):
                        result = defaultdict(int)
                        for (p, left) in basis[k]:
                            for (q, right) in basis[l]:
                                for pairs, count in dicke_counts(m, j, p, q):
                                    for index, value in rows.get((t, a, *pairs), {}).items():
                                        result[index] += left * right * count * value
                        upper.append({index: value for index, value in result.items() if value})
                if any(upper):
                    yield (transpose, t, a, r, j), len(basis), upper


def model():
    representatives, lookup = signed_orbits()
    return (
        representatives, equalities(lookup, len(representatives)),
        list(spin_blocks(original_rows(lookup), False)) + list(spin_blocks(transpose_rows(lookup), True)),
    )


def psd(entries, size):
    matrix = [[Fraction(0)] * size for _ in range(size)]
    index = 0
    for col in range(size):
        for row in range(col + 1):
            matrix[row][col] = matrix[col][row] = entries[index]
            index += 1
    for k in range(size):
        pivot = matrix[k][k]
        if pivot < 0:
            return False
        if not pivot:
            if any(matrix[k][j] for j in range(k + 1, size)):
                return False
            continue
        for i in range(k + 1, size):
            for j in range(i, size):
                matrix[i][j] -= matrix[k][i] * matrix[k][j] / pivot
                matrix[j][i] = matrix[i][j]
    return True


def verify(certificate, setup):
    representatives, (equalities, targets), blocks = setup
    vector = [Fraction(value) for value in certificate["weights"]]
    if len(vector) != len(representatives):
        raise ValueError("Wrong variable count")
    if any(sum(coef * x for coef, x in zip(row, vector)) != target
           for row, target in zip(equalities, targets)):
        raise ValueError("An exact marginal identity failed")
    for name, size, data in blocks:
        if not psd([sum(coef * vector[i] for i, coef in row.items()) for row in data], size):
            raise ValueError(f"Nonpositive block {name}")
    return {"verified": True, "variables": len(vector), "blocks": len(blocks),
            "largest_block": max(size for _, size, _ in blocks), "marginal_equations": len(targets)}


def affine_system(equalities, targets):
    from sympy import Matrix

    rows = [row + [target] for row, target in zip(equalities, targets) if any(row) or target]
    rref, pivots = Matrix(rows).rref()
    variable_count = len(equalities[0])
    assert variable_count not in pivots
    free = [i for i in range(variable_count) if i not in pivots]
    translation = [Fraction(0)] * variable_count
    directions = [dict() for _ in range(variable_count)]
    for j, i in enumerate(free):
        directions[i][j] = Fraction(1)
    for k, i in enumerate(pivots):
        translation[i] = Fraction(rref[k, -1])
        directions[i] = {j: -Fraction(rref[k, l]) for j, l in enumerate(free) if rref[k, l]}
    return translation, directions, len(free)


def solve(setup):
    import clarabel
    from scipy import sparse

    reps, (equalities, targets), blocks = setup
    translation, directions, free_count = affine_system(equalities, targets)
    translation_float = np.array(translation, dtype=float)
    linear = np.zeros((len(reps), free_count))
    for i, direction in enumerate(directions):
        for j, value in direction.items():
            linear[i, j] = float(value)
    cone_matrices, cone_rhs, cones = [], [], []
    for _, size, data in blocks:
        values = np.zeros((len(data), len(reps)))
        for i, row in enumerate(data):
            for j, coefficient in row.items():
                values[i, j] = coefficient
        diagonals = [j * (j + 3) // 2 for j in range(size)]
        norms = [max(np.max(np.abs(values[index])), 1) for index in diagonals]
        row_factors = [(1 if i == j else sqrt(2)) / sqrt(norms[i] * norms[j])
                       for j in range(size) for i in range(j + 1)]
        values *= np.array(row_factors)[:, None]
        margin = np.zeros(len(data))
        margin[diagonals] = 1
        cone_matrices.append(np.column_stack((-(values @ linear), margin)))
        cone_rhs.append(values @ translation_float)
        cones.append(clarabel.PSDTriangleConeT(size))
    cones.append(clarabel.NonnegativeConeT(1))
    objective = np.zeros(free_count + 1)
    objective[-1] = -1
    constraint = np.vstack((*cone_matrices, -objective[None, :]))
    bound = np.concatenate((*cone_rhs, [1.0]))
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.max_iter = 100
    settings.max_threads = 1
    settings.time_limit = 120.0
    settings.tol_gap_abs = 1e-10
    settings.tol_feas = 1e-10
    # Keep the solver's finite iteration and wall-clock limits.
    result = clarabel.DefaultSolver(
        sparse.csc_matrix((len(objective), len(objective))), objective,
        sparse.csc_matrix(constraint), bound, cones, settings,
    ).solve()
    info = {"solver_status": str(result.status), "iterations": result.iterations,
            "scaled_margin": float(result.x[-1]), "variables": len(reps),
            "free_variables": free_count, "blocks": len(blocks),
            "largest_block": max(size for _, size, _ in blocks),
            "primal_residual": float(result.r_prim), "dual_residual": float(result.r_dual)}
    if str(result.status) not in ("Solved", "AlmostSolved"):
        return None, info
    for denominator in (10**6, 10**9, 10**12, 10**15):
        free = [Fraction(round(value * denominator), denominator) for value in result.x[:-1]]
        vector = [constant + sum(value * free[j] for j, value in direction.items())
                  for constant, direction in zip(translation, directions)]
        certificate = {"weights": list(map(str, vector))}
        try:
            return certificate, {**info, **verify(certificate, setup)}
        except ValueError:
            continue
    return None, {**info, "exact_recovery": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--find", type=Path)
    mode.add_argument("--verify", type=Path)
    args = parser.parse_args()
    setup = model()
    if args.verify:
        result = verify(json.loads(args.verify.read_text()), setup)
    else:
        certificate, result = solve(setup)
        if certificate is not None:
            args.find.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps(result, sort_keys=True))
    return 0 if result.get("verified") else 1


if __name__ == "__main__":
    raise SystemExit(main())
