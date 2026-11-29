"""Exact product-vector tests of a full-copy partial transpose."""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
import json
from math import comb, factorial, lcm, prod
from pathlib import Path

from three_copy_coherences import (
    column_for, equations, full_pair_coefficients, legal_counts, marginal_counts,
    orbit_vector, pair_compositions, pair_counts, verify,
)
from three_copy_relaxation import K, N, compositions

LOCAL_WORDS = tuple(product(range(3), repeat=3))
TEST_COUNTS = tuple(compositions(N))


def permutation_expectation(vector, permutation):
    """Evaluate the partial transpose of a copy permutation on a real vector."""
    value = 0
    for col in LOCAL_WORDS:
        row = tuple(col[i] for i in permutation)
        value += vector.get((row[0], row[1], col[2]), 0) * vector.get(
            (col[0], col[1], row[2]), 0
        )
    return value


def local_table():
    plus = defaultdict(int)
    minus = defaultdict(int)
    for i in range(3):
        plus[i, 0, i] += 1
        plus[0, i, i] += 1
        minus[i, 0, i] += 1
        minus[0, i, i] -= 1
    vectors = ({(0, 0, 1): 1}, {(0, 1, 2): 1, (1, 0, 2): -1}, plus, minus)
    table = []
    for vector, parity in zip(vectors, (1, -1, 1, -1)):
        norm = sum(value**2 for value in vector.values())
        assert all(
            vector.get((b, a, c), 0) == parity * vector.get((a, b, c), 0)
            for a, b, c in LOCAL_WORDS
        )
        sym = Fraction(0)
        anti = Fraction(0)
        for permutation in permutations(range(3)):
            expectation = permutation_expectation(vector, permutation)
            inversions = sum(permutation[i] > permutation[j] for i in range(3) for j in range(i+1, 3))
            sym += Fraction(expectation, 60 * norm)
            anti += Fraction((-1)**inversions * expectation, 6 * norm)
        cycle = permutation_expectation(vector, (2, 0, 1))
        assert cycle == permutation_expectation(vector, (1, 2, 0))
        charged = Fraction(norm - cycle, 24 * norm)
        table.append((sym, anti, charged, parity * charged, parity * charged, charged))
    return tuple(table)


TABLE = local_table()
SCALE = lcm(*(value.denominator for row in TABLE for value in row))
INTEGER_TABLE = tuple(tuple(int(value * SCALE) for value in row) for row in TABLE)


@lru_cache(maxsize=None)
def product_polynomial(counts):
    """Numerators, before dividing by the number of site assignments."""
    coefficients = {(0, 0, 0, 0): 1}
    for label, count in enumerate(counts):
        for _ in range(count):
            next_coefficients = defaultdict(int)
            for powers, value in coefficients.items():
                if value:
                    for test, row in enumerate(INTEGER_TABLE):
                        if row[label]:
                            lifted = list(powers)
                            lifted[test] += 1
                            next_coefficients[tuple(lifted)] += value * row[label]
            coefficients = next_coefficients
    return tuple(coefficients.get(counts, 0) for counts in TEST_COUNTS)


def screen_column(counts, sign):
    values = [0] * len(TEST_COUNTS)
    for pairs, coefficient in full_pair_coefficients(counts, sign).items():
        if coefficient:
            values = [a + coefficient * b for a, b in zip(values, product_polynomial(pairs))]
    return tuple(values)


def screen_witness(certificate):
    verify(certificate)
    totals = [Fraction(0)] * len(TEST_COUNTS)
    for term in certificate["terms"]:
        column = screen_column(tuple(term["counts"]), term["sign"])
        weight = Fraction(term["weight"])
        totals = [a + weight * b for a, b in zip(totals, column)]
    negatives = sum(value < 0 for value in totals)
    result = {"tests": len(totals), "negative": negatives}
    if negatives:
        def expectation(i):
            count = TEST_COUNTS[i]
            arrangements = factorial(N) // prod(factorial(n) for n in count)
            return totals[i] / (4 * SCALE**N * arrangements)
        index = min((i for i, value in enumerate(totals) if value < 0), key=expectation)
        result["negative_test_counts"] = TEST_COUNTS[index]
        result["expectation"] = str(expectation(index))
    return result


@lru_cache(maxsize=1)
def generator_terms():
    return tuple(
        (counts, sign) for counts in pair_compositions(N) for sign in (0, -1, 1)
        if legal_counts(counts, sign)
    )


def solver_model():
    import numpy as np

    generators = generator_terms()
    equality = np.asarray([column_for(*generator) for generator in generators], dtype=np.int64).T
    targets = equations()[1]
    exact_screen = list(zip(*(screen_column(*generator) for generator in generators)))
    eq_indices = [i for i, row in enumerate(equality) if any(row)]
    screen_indices = [i for i, row in enumerate(exact_screen) if any(row)]
    eq_factors = np.max(np.abs(equality[eq_indices]), axis=1)
    screen_factors = [max(map(abs, exact_screen[i])) for i in screen_indices]
    inequality = np.array([
        [value / factor for value in exact_screen[i]]
        for i, factor in zip(screen_indices, screen_factors)
    ])
    return equality, targets, exact_screen, eq_indices, screen_indices, eq_factors, screen_factors, inequality


def find_screened_witness():
    import numpy as np
    from scipy.optimize import linprog
    from sympy import Matrix

    (equality, targets, exact_screen, eq_indices, screen_indices,
     eq_factors, _, inequality) = solver_model()
    generators = generator_terms()
    result = linprog(
        np.zeros(len(generators)), A_eq=equality[eq_indices] / eq_factors[:, None],
        b_eq=[float(targets[i]) / factor for i, factor in zip(eq_indices, eq_factors)],
        A_ub=-inequality, b_ub=np.zeros(len(inequality)), method="highs",
    )
    details = {
        "solver_status": int(result.status), "message": result.message,
        "tested_generators": len(generators), "nonzero_screen_rows": len(inequality),
    }
    if not result.success:
        return None, details
    for threshold in (1e-8, 1e-10, 1e-12):
        support = [i for i, value in enumerate(result.x) if value > threshold]
        active = [screen_indices[i] for i, slack in enumerate(result.ineqlin.residual)
                  if slack < threshold]
        lhs = [[int(equality[j, i]) for i in support] for j in eq_indices]
        lhs += [[exact_screen[j][i] for i in support] for j in active]
        rhs = [targets[j] for j in eq_indices] + [0] * len(active)
        try:
            solution, parameters = Matrix(lhs).gauss_jordan_solve(Matrix(rhs))
        except ValueError:
            continue
        if len(parameters) or any(value < 0 for value in solution):
            continue
        terms = []
        for i, weight in zip(support, solution):
            if weight:
                counts, sign = generators[i]
                terms.append({"counts": list(counts), "sign": sign, "weight": str(weight)})
        certificate = {"terms": terms}
        check = screen_witness(certificate)
        if not check["negative"]:
            return certificate, {**details, **check}
    return None, {**details, "exact_recovery": False}


def outside_cone_value(specification, y, z):
    words = [tuple(map(int, word)) for word in specification["orbits"]]
    coefficients = specification["coefficients"]
    if len(words) != len(coefficients) or len(words) < 3 or any(
        type(value) is not int or value == 0 for value in coefficients
    ):
        raise ValueError("Invalid orbit superposition")
    types = tuple(min(label, 2) for label in words[0])
    vector = {}
    for word, coefficient in zip(words, coefficients):
        if len(word) != N or any(label not in range(4) for label in word) or (
            tuple(min(label, 2) for label in word) != types
        ) or (word.count(2) - word.count(3)) % 3:
            raise ValueError("Invalid charge word")
        for member, sign in orbit_vector(word, word.count(1)):
            if member in vector:
                raise ValueError("Orbits must be distinct")
            vector[member] = coefficient * sign
    total = Fraction(0)
    for row, left in vector.items():
        for col, right in vector.items():
            counts = pair_counts(row, col)
            marginal = sum(a * b for a, b in zip(y, marginal_counts(counts)) if a and b)
            screen = sum(a * b for a, b in zip(z, product_polynomial(counts)) if a and b)
            total += left * right * (marginal - screen)
    return 4 * total / sum(value**2 for value in vector.values())


def verify_separator(certificate):
    y = [Fraction(value) for value in certificate["marginal_dual"]]
    z = [Fraction(value) for value in certificate["screen_dual"]]
    if len(y) != len(equations()[1]) or len(z) != len(TEST_COUNTS) or min(z) < 0:
        raise ValueError("Invalid dual dimensions or sign")
    generators = generator_terms()
    for generator in generators:
        marginal_value = sum(a * b for a, b in zip(y, column_for(*generator)) if a and b)
        screen_value = sum(a * b for a, b in zip(z, screen_column(*generator)) if a and b)
        if marginal_value < screen_value:
            raise ValueError("Negative value on a positive generator")
    objective = sum(a * b for a, b in zip(y, equations()[1]))
    if objective >= 0:
        raise ValueError("Separator does not exclude the marginal target")
    result = {
        "verified": True, "tested_generators": len(generators),
        "separator_value": str(objective),
    }
    if "outside_cone_direction" in certificate:
        value = outside_cone_value(certificate["outside_cone_direction"], y, z)
        if value >= 0:
            raise ValueError("The proposed outside direction has nonnegative value")
        result["outside_cone_value"] = str(value)
    return result


def separate_screened_cone():
    import numpy as np
    from scipy.optimize import linprog

    (equality, targets, exact_screen, eq_indices, screen_indices,
     eq_factors, screen_factors, inequality) = solver_model()
    normalized = equality[eq_indices] / eq_factors[:, None]
    result = linprog(
        [float(targets[i]) / factor for i, factor in zip(eq_indices, eq_factors)]
        + [0] * len(screen_indices),
        A_ub=np.concatenate((-normalized.T, inequality.T), axis=1),
        b_ub=np.zeros(len(generator_terms())),
        bounds=[(-1, 1)] * len(eq_indices) + [(0, 1)] * len(screen_indices), method="highs",
    )
    if not result.success:
        return None, {"solver_status": int(result.status)}
    for denominator in (100, 10_000, 1_000_000):
        y, z = [Fraction(0)] * len(targets), [Fraction(0)] * len(TEST_COUNTS)
        for i, factor, value in zip(eq_indices, eq_factors, result.x):
            y[i] = Fraction(round(float(value) * denominator), denominator * int(factor))
        for i, factor, value in zip(screen_indices, screen_factors, result.x[len(eq_indices):]):
            z[i] = Fraction(max(0, round(float(value) * denominator)), denominator * factor)
        minimum = min(
            sum(a * int(b) for a, b in zip(y, equality[:, j]) if a and b)
            - sum(z[i] * row[j] for i, row in enumerate(exact_screen) if z[i] and row[j])
            for j in range(len(generator_terms()))
        )
        correction = max(Fraction(0), -minimum) / (4 * comb(N, K))
        y = [a + correction if target else a for a, target in zip(y, targets)]
        certificate = {"marginal_dual": list(map(str, y)), "screen_dual": list(map(str, z))}
        try:
            return certificate, verify_separator(certificate)
        except ValueError:
            continue
    return None, {"exact_separator_found": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("extension", nargs="?", type=Path)
    parser.add_argument("--find", type=Path, help="seek a rational extension that passes the tests")
    parser.add_argument("--separate", type=Path)
    parser.add_argument("--verify-separator", type=Path)
    args = parser.parse_args()
    if args.separate is not None:
        certificate, status = separate_screened_cone()
        print(json.dumps(status, sort_keys=True))
        if certificate is None:
            return 1
        args.separate.write_text(json.dumps(certificate, separators=(",", ":")) + "\n")
        return 0
    if args.verify_separator is not None:
        print(json.dumps(verify_separator(json.loads(args.verify_separator.read_text())), sort_keys=True))
        return 0
    if args.extension is None:
        parser.error("supply an extension or use a separator option")
    result = screen_witness(json.loads(args.extension.read_text()))
    result["local_table"] = [[str(value) for value in row] for row in TABLE]
    if args.find:
        certificate, result["replacement"] = find_screened_witness()
        if certificate is not None:
            args.find.write_text(json.dumps(certificate, separators=(",", ":")) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
