"""Screen the factorized three-copy witness with exact realignment bounds."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import permutations, product
import json
from math import comb, factorial, lcm, prod
from pathlib import Path

from three_copy_factorization import TRACE, multinomial
from three_copy_factorized_sdp import factorized_model
from three_copy_ppt_sdp import signed_orbits, verify


# Pairs represent a + b omega, where omega**2 = -1 - omega.
ZERO = (0, 0)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(x, k):
    return x[0] * k, x[1] * k


def mul(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - b * d


def conj(x):
    return x[0] - x[1], -x[1]


def absolute_square(x):
    a, b = x
    return a * a - a * b + b * b


def inner(left, right):
    value = ZERO
    for x, y in zip(left, right, strict=True):
        value = add(value, mul(conj(x), y))
    return value


def local_matrices():
    """Local normalized pair basis T,A,++,+-,-+,-- as sparse matrices."""
    identity, flip, cycle, inverse = (0, 1, 2), (1, 0, 2), (2, 0, 1), (1, 2, 0)
    perms = tuple(permutations(range(3)))
    signs = [(-1)**sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3))
             for p in perms]
    plus = [(identity, 1, 0, 24), (cycle, -1, -1, 24), (inverse, 0, 1, 24)]
    minus = [(identity, 1, 0, 24), (cycle, 0, 1, 24), (inverse, -1, -1, 24)]
    terms = [
        [(p, 1, 0, 60) for p in perms],
        [(p, sign, 0, 6) for p, sign in zip(perms, signs)],
        plus,
        [(tuple(flip[i] for i in p), a, b, den) for p, a, b, den in plus],
        [(tuple(flip[i] for i in p), a, b, den) for p, a, b, den in minus],
        minus,
    ]
    words = tuple(product(range(3), repeat=3))
    matrices = []
    for column in terms:
        values = defaultdict(lambda: ZERO)
        for p, a, b, denominator in column:
            for ket in words:
                bra = tuple(ket[i] for i in p)
                values[bra, ket] = add(values[bra, ket], (Fraction(a, denominator),
                                                          Fraction(b, denominator)))
        matrices.append(values)
    return matrices


def contracted_columns(matrices, input_diagonal):
    words = tuple(product(range(3), repeat=2))
    columns = []
    for matrix in matrices:
        values = []
        for bra, ket in product(words, repeat=2):
            entries = [scale(matrix[bra + (j,), ket + (j,)], entry)
                       for j, entry in enumerate(input_diagonal)]
            values.append(tuple(map(sum, zip(*entries))))
        columns.append(values)
    return columns


def orthogonal_coordinates(columns):
    """Express columns in an exact, unnormalized orthogonal local basis."""
    basis, norms, coordinates = [], [], []
    for column in columns:
        residual = column
        weights = []
        for direction, norm in zip(basis, norms):
            coordinate = scale(inner(direction, residual), 1 / norm)
            residual = [add(x, scale(mul(coordinate, y), -1))
                        for x, y in zip(residual, direction)]
            weights.append(coordinate)
        norm, imaginary = inner(residual, residual)
        if imaginary or norm < 0:
            raise ValueError("Invalid local Hilbert–Schmidt norm")
        if norm:
            basis.append(residual)
            norms.append(norm)
            weights.append((1, 0))
        coordinates.append(weights)
    padded = [row + [ZERO] * (len(basis) - len(row)) for row in coordinates]
    for i, j in product(range(len(columns)), repeat=2):
        expected = [scale(mul(conj(a), b), norm)
                    for a, b, norm in zip(padded[i], padded[j], norms)]
        if tuple(map(sum, zip(*expected))) != inner(columns[i], columns[j]):
            raise ValueError("Local basis does not reproduce the original Gram")
    return padded, norms


def local_data():
    matrices = local_matrices()
    ordinary = contracted_columns(matrices, (1, 1, 1))
    traceless = contracted_columns(matrices, (1, -1, 0))
    pairs = tuple(product(range(3), repeat=2))
    for column, (a, b) in zip(ordinary, TRACE, strict=True):
        expected = [(Fraction(a * (x == y) + b * (x == y[::-1]), 24), 0)
                    for x, y in product(pairs, repeat=2)]
        if column != expected:
            raise ValueError("Identity contraction disagrees with the earlier trace table")
    left, left_norms = orthogonal_coordinates(ordinary)
    right, right_norms = orthogonal_coordinates(traceless)
    if (len(left_norms), len(right_norms)) != (2, 4):
        raise ValueError("Unexpected trivial and adjoint transfer ranks")
    return [a + b for a, b in zip(left, right)], left_norms + right_norms, (ordinary, traceless)


def sector_norms(source, n, coordinates, norms):
    """Squared norms of R(A) for one normalized input of each support size."""
    answer = [Fraction(0)] * (n + 1)
    for counts, norm in word_norms(source, n, coordinates, norms).items():
        weight = sum(counts[2:])
        answer[weight] += multinomial(counts[:2]) * multinomial(counts[2:]) * norm
    return answer


def word_norms(source, n, coordinates, norms):
    """Squared norms of the orthogonal output words for fixed input support."""
    denominator = lcm(*(Fraction(x).denominator for row in coordinates for pair in row for x in pair))
    source_denominator = lcm(*(value.denominator for value in source.values()))
    transfer = [[(i, tuple(int(denominator * x) for x in value))
                 for i, value in enumerate(row) if value != ZERO] for row in coordinates]

    @cache
    def substitute(counts):
        if not any(counts):
            return {(0,) * 6: (1, 0)}
        label = next(i for i, count in enumerate(counts) if count)
        previous = list(counts)
        previous[label] -= 1
        result = defaultdict(lambda: ZERO)
        for powers, coefficient in substitute(tuple(previous)).items():
            for i, factor in transfer[label]:
                target = powers[:i] + (powers[i] + 1,) + powers[i + 1:]
                result[target] = add(result[target], mul(coefficient, factor))
        return {key: value for key, value in result.items() if value != ZERO}

    polynomial = defaultdict(lambda: ZERO)
    for counts, value in source.items():
        scalar = int(source_denominator * value)
        if scalar:
            for powers, coefficient in substitute(counts).items():
                polynomial[powers] = add(polynomial[powers], scale(coefficient, scalar))
    substitute.cache_clear()

    global_denominator = 4 * source_denominator * denominator**n
    answer = {}
    for counts, coefficient in polynomial.items():
        if coefficient == ZERO:
            continue
        weight = sum(counts[2:])
        norm = prod(d**k for d, k in zip(norms, counts))
        word_denominator = global_denominator * multinomial(counts)
        answer[counts] = (absolute_square(coefficient) * norm
                          / (word_denominator**2 * 3**(n - weight) * 2**weight))
    return answer


def direct_norm(source, n, support, columns):
    """Direct uncompressed Hilbert–Schmidt contraction for small controls."""
    expansion = []
    for word in product(range(6), repeat=n):
        histogram = Counter(word)
        counts = tuple(histogram[i] for i in range(6))
        if counts in source:
            expansion.append((word, source[counts] / (4 * multinomial(counts))))
    total = ZERO
    for (a, x), (b, y) in product(expansion, repeat=2):
        entry = (x * y, 0)
        for i, (j, k) in enumerate(zip(a, b)):
            local = columns[int(i in support)]
            entry = mul(entry, inner(local[j], local[k]))
        total = add(total, entry)
    if total[1]:
        raise ValueError("Direct norm has an imaginary part")
    return total[0] / (3**(n - len(support)) * 2**len(support))


def sector_masses(n):
    return [sum(Fraction((-1)**(s - j) * comb(s, j), 3**(n - j + min(j, n - j)))
                for j in range(s + 1)) for s in range(n + 1)]


def demands(alpha, masses):
    n = len(alpha) - 1
    if any(not mass and norm for norm, mass in zip(alpha, masses)):
        raise ValueError("Realignment has nonzero low-weight sectors")
    return {s: comb(n, s) * 8**(2 * s) * alpha[s] / mass
            for s, mass in enumerate(masses) if mass > 0}


def controls(coordinates, norms, columns):
    matrices = local_matrices()
    words = tuple(product(range(3), repeat=3))
    ranks = (10, 1, 8, 8, 8, 8)
    # The two-site qutrit Bell state is AME. Project its third moment into
    # the orthogonal pair basis using its maximally entangled local dimension 27.
    source = defaultdict(Fraction)
    for i, j in product(range(6), repeat=2):
        x = [conj(matrices[i][a, b]) for a, b in product(words, repeat=2)]
        y = [matrices[j][a, b] for a, b in product(words, repeat=2)]
        value, imaginary = scale(inner(x, y), Fraction(4 * ranks[i] * ranks[j], 27))
        if imaginary:
            raise ValueError("Bell control has imaginary coefficients")
        counts = tuple((i == k) + (j == k) for k in range(6))
        source[counts] += value
    source = {k: v for k, v in source.items() if v}
    alpha = sector_norms(source, 2, coordinates, norms)
    for support in ((), (0,), (1,), (0, 1)):
        if alpha[len(support)] != direct_norm(source, 2, support, columns):
            raise ValueError("Direct Bell contraction disagrees with the sector transfer")
    mass = sector_masses(2)
    budget = demands(alpha, mass)
    if budget[0] != Fraction(2, 81) or budget[2] > Fraction(32, 81):
        raise ValueError("Bell control violates a realignment bound")
    return {"bell_alpha": list(map(str, alpha)), "bell_demands": {s: str(v) for s, v in budget.items()},
            "direct_support_checks": 4, "local_gram_ranks": [2, 4]}


def moment_budget(n, k, required):
    """Check an exact probability budget, using HiGHS only to suggest a basis."""
    import numpy as np
    from scipy.optimize import linprog
    from sympy import Matrix

    counts = [(a, b, n - a - b) for a in range(n + 1) for b in range(n - a + 1)]
    powers = [(i, j) for i in range(k + 1) for j in range(k - i + 1)]
    constraints = [[comb(a, i) * comb(b, j) for a, b, _ in counts] for i, j in powers]
    target = [comb(n, i) * comb(n - i, j) * Fraction(2, 81)**i * Fraction(32, 81)**j
              for i, j in powers]
    lower = [required.get(b, Fraction(0)) if c == 0 else Fraction(0) for a, b, c in counts]
    residual = [b - sum(a * minimum for a, minimum in zip(row, lower))
                for row, b in zip(constraints, target)]
    # m[n,0,0] is fixed by X2. The residual variable for that point is zero.
    matrix = [row[:-1] for row in constraints]
    numeric = np.array(matrix, dtype=float)
    rhs = np.array(residual, dtype=float)
    row_scales = np.max(np.abs(numeric), axis=1)
    approximate = linprog(np.zeros(len(counts) - 1), A_eq=numeric / row_scales[:, None],
                          b_eq=rhs / row_scales, bounds=(0, None), method="highs-ds",
                          options={"time_limit": 20.0, "primal_feasibility_tolerance": 1e-10,
                                   "dual_feasibility_tolerance": 1e-10})
    result = {"probability_variables": len(counts), "independent_moment_rows": len(powers),
              "solver_status": approximate.message, "status": "inconclusive"}
    if approximate.success:
        basis = [i for i, x in enumerate(approximate.x) if x > 0]
        exact = Matrix([[row[i] for i in basis] for row in matrix])
        try:
            weights, parameters = exact.gauss_jordan_solve(Matrix(residual))
        except ValueError:
            return result
        if parameters.rows or any(w < 0 for w in weights):
            return result
        probabilities = lower[:]
        for i, w in zip(basis, weights):
            probabilities[i] += Fraction(w)
        if any(sum(a * x for a, x in zip(row, probabilities)) != b
               for row, b in zip(constraints, target)):
            raise ValueError("Recovered budget fails exact probability moments")
        return {**result, "status": "exact_feasible",
                "probabilities": [[*row, str(p)] for row, p in zip(counts, probabilities) if p]}
    if approximate.status == 2:
        dual = linprog(rhs, A_ub=-numeric.T, b_ub=np.zeros(numeric.shape[1]),
                       bounds=(-1, 1), method="highs-ds", options={"time_limit": 20.0})
        if dual.success:
            for denominator_limit in (100, 10_000, 1_000_000):
                y = [Fraction(float(x)).limit_denominator(denominator_limit) for x in dual.x]
                # The first row is one everywhere, so it also repairs rounding error.
                y[0] += max(Fraction(0), -min(sum(a * x for a, x in zip(col, y))
                                             for col in zip(*matrix)))
                value = sum(x * b for x, b in zip(y, residual))
                if value < 0 and all(sum(a * x for a, x in zip(col, y)) >= 0 for col in zip(*matrix)):
                    return {**result, "status": "exact_infeasible", "dual": list(map(str, y)),
                            "dual_objective": str(value)}
    return result


def check_probability_certificate(rows, n, k, required):
    probabilities = {}
    for a, b, c, value in rows:
        key = a, b, c
        if any(type(x) is not int or x < 0 for x in key) or sum(key) != n or key in probabilities:
            raise ValueError("Invalid isotypic count")
        weight = Fraction(value)
        if weight < 0:
            raise ValueError("Negative isotypic probability")
        probabilities[key] = weight
    if probabilities.get((n, 0, 0), 0) != required[0]:
        raise ValueError("The probability of all trivial labels differs from the fixed X2 norm")
    if any(probabilities.get((n - s, s, 0), 0) < v for s, v in required.items()):
        raise ValueError("A realignment demand exceeds its isotypic budget")
    tests = 0
    for i in range(k + 1):
        for j in range(k - i + 1):
            for ell in range(k - i - j + 1):
                lhs = sum(p * comb(a, i) * comb(b, j) * comb(c, ell)
                          for (a, b, c), p in probabilities.items())
                rhs = (multinomial((i, j, ell, n - i - j - ell)) * Fraction(2, 81)**i
                       * Fraction(32, 81)**j * Fraction(47, 81)**ell)
                if lhs != rhs:
                    raise ValueError(f"An exact isotypic moment failed at {(i, j, ell)}")
                tests += 1
    return tests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true", help="verify an existing feasible report without a solver")
    args = parser.parse_args()
    witness = json.loads(args.witness.read_text())
    inherited = verify(witness, factorized_model())
    coordinates, norms, columns = local_data()
    report = {"inherited_ppt": inherited, "controls": controls(coordinates, norms, columns)}
    representatives, lookup = signed_orbits()
    weights = list(map(Fraction, witness["weights"]))
    n = sum(representatives[0])
    source = {counts: sign * weights[i] for counts, (i, sign) in lookup.items() if sign}
    alpha = sector_norms(source, n, coordinates, norms)
    masses = sector_masses(n)
    required = demands(alpha, masses)
    known_two_copy_norm = sum(comb(n, s) * mass**2 / 8**s for s, mass in enumerate(masses))
    if required[0] != known_two_copy_norm:
        raise ValueError("The trivial transfer block disagrees with the fixed X2 norm")
    total = sum(required.values())
    cap = Fraction(34, 81)**5
    report.update({
        "alphas": list(map(str, alpha)),
        "sector_masses": list(map(str, masses)),
        "required_budget": {s: str(v) for s, v in required.items()},
        "total_required_budget": str(total),
        "five_site_cap": str(cap),
    })
    if args.verify:
        saved = json.loads(args.output.read_text())
        if any(saved.get(key) != value for key, value in json.loads(json.dumps(report)).items()):
            raise ValueError("The saved report disagrees with exact sector recomputation")
        report["budget"] = saved["budget"]
        if report["budget"]["status"] != "exact_feasible":
            raise ValueError("Expected a feasible probability certificate")
    else:
        report["budget"] = (moment_budget(n, 5, required) if total <= cap
                            else {"status": "exact_cap_violation"})
    checks = None
    if report["budget"]["status"] == "exact_feasible":
        checks = check_probability_certificate(report["budget"]["probabilities"], n, 5, required)
    if not args.verify:
        args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"budget": report["budget"]["status"], "total": float(total),
                      "cap": float(cap), "controls": report["controls"],
                      "full_exact_moment_checks": checks}, sort_keys=True))


if __name__ == "__main__":
    main()
