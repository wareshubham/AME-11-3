"""Test exact copy-factorization equations for an AME(11,3) three-copy moment."""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
import json
from math import comb, factorial, prod
from pathlib import Path

from three_copy_coherences import K, N, pair_compositions
from three_copy_ppt_sdp import signed_orbits

# Columns in the local T,A,++,+-,-+,-- operator basis.
# The trace coefficients are in the two-copy I,F basis, scaled by 24.
TRACE = ((2, 2), (4, -4), (3, -1), (-1, 3), (-1, 3), (3, -1))
# Coefficients for I3/3 tensor I or F, with the factor 1/3 removed.
EMBED = ((10, 10), (1, -1), (8, 0), (0, 8), (0, 8), (8, 0))


def multiply_linear(polynomial, a, b):
    result = [0] * (len(polynomial) + 1)
    for i, value in enumerate(polynomial):
        result[i] += a * value
        result[i + 1] += b * value
    return result


def polynomial(counts, table):
    result = [1]
    for count, (a, b) in zip(counts, table):
        for _ in range(count):
            result = multiply_linear(result, a, b)
    return tuple(result)


@lru_cache(maxsize=None)
def trace_polynomial(counts):
    return polynomial(counts, TRACE)


def multinomial(counts):
    return factorial(sum(counts)) // prod(factorial(x) for x in counts)


def two_copy_coefficients():
    """Coefficients per swap pattern, by the inverse of the local 2x2 trace matrix."""
    coefficients = []
    for w in range(N + 1):
        total = Fraction(0)
        for size in range(N + 1):
            for intersection in range(max(0, size + w - N), min(w, size) + 1):
                distance = w + size - 2 * intersection
                multiplicity = comb(w, intersection) * comb(N - w, size - intersection)
                total += Fraction(
                    multiplicity * (-1)**distance * 3**(N - distance),
                    24**N * 3**min(size, N - size),
                )
        coefficients.append(total)
    return coefficients


def swap_moment(coefficients, size):
    return sum(
        coefficients[w] * comb(size, i) * comb(N - size, w - i)
        * 9**(N - (size + w - 2 * i)) * 3**(size + w - 2 * i)
        for w in range(N + 1)
        for i in range(max(0, w + size - N), min(w, size) + 1)
    )


def check_local_tables():
    """Check both tables by applying small permutation matrices over Q(omega)."""
    identity, flip, cycle, inverse = (0, 1, 2), (1, 0, 2), (2, 0, 1), (1, 2, 0)
    perms = tuple(permutations(range(3)))
    signed = [
        (-1)**sum(perm[i] > perm[j] for i in range(3) for j in range(i + 1, 3))
        for perm in perms
    ]
    terms = [
        [(perm, 1, 0, 60) for perm in perms],
        [(perm, sign, 0, 6) for perm, sign in zip(perms, signed)],
        [(identity, 1, 0, 24), (cycle, -1, -1, 24), (inverse, 0, 1, 24)],
        [],
        [],
        [(identity, 1, 0, 24), (cycle, 0, 1, 24), (inverse, -1, -1, 24)],
    ]
    for output, projector in ((3, 2), (4, 5)):
        terms[output] = [
            (tuple(flip[i] for i in perm), a, b, divisor)
            for perm, a, b, divisor in terms[projector]
        ]
    diagonal = (Fraction(0), Fraction(0))
    words = tuple(product(range(3), repeat=3))
    matrices = []
    for column in terms:
        entries = defaultdict(lambda: diagonal)
        for perm, a, b, divisor in column:
            for ket in words:
                bra = tuple(ket[i] for i in perm)
                old_a, old_b = entries[bra, ket]
                entries[bra, ket] = old_a + Fraction(a, divisor), old_b + Fraction(b, divisor)
        matrices.append(entries)
    for column, matrix in enumerate(matrices):
        a, b = TRACE[column]
        for bra, ket in product(product(range(3), repeat=2), repeat=2):
            entries = [matrix[bra + (c,), ket + (c,)] for c in range(3)]
            expected = Fraction(a * (bra == ket) + b * (bra == ket[::-1]), 24)
            assert tuple(sum(x) for x in zip(*entries)) == (expected, 0)
    for row, perm in enumerate((identity, flip)):
        for bra, ket in product(words, repeat=2):
            scalar = sum(weights[row] * matrix[bra, ket][0] for weights, matrix in zip(EMBED, matrices))
            imaginary = sum(weights[row] * matrix[bra, ket][1] for weights, matrix in zip(EMBED, matrices))
            assert imaginary == 0 and scalar == (bra == tuple(ket[i] for i in perm))


def equations():
    check_local_tables()
    representatives, lookup = signed_orbits()
    source = [(counts, var, sign) for counts, (var, sign) in lookup.items() if sign]
    t2 = two_copy_coefficients()
    assert all(swap_moment(t2, size) == Fraction(1, 3**min(size, N - size))
               for size in range(N + 1))
    matrix, targets, labels = [], [], []
    rest = N - K
    for observed in pair_compositions(K):
        rows = [defaultdict(int) for _ in range(rest + 1)]
        for full, variable, sign in source:
            if any(k > n for n, k in zip(full, observed)):
                continue
            selections = prod(comb(n, k) for n, k in zip(full, observed))
            remaining = tuple(n - k for n, k in zip(full, observed))
            for b, value in enumerate(trace_polynomial(remaining)):
                if value:
                    rows[b][variable] += sign * selections * value
        embedded = polynomial(observed, EMBED)
        for b, row in enumerate(rows):
            # A retained ordered pair of count "observed" and a fixed exterior
            # swap pattern of weight b have this many site assignments.
            assignments = comb(N, K) * multinomial(observed) * comb(rest, b)
            target = sum(value * t2[b + j] for j, value in enumerate(embedded))
            target *= Fraction(4 * assignments * 24**rest, 3**K)
            matrix.append({i: value for i, value in row.items() if value})
            targets.append(target)
            labels.append((observed, b))
    return representatives, matrix, targets, labels


def subtract(destination, source, factor):
    for index, value in source.items():
        updated = destination.get(index, 0) - factor * value
        if updated:
            destination[index] = updated
        else:
            destination.pop(index, None)


def row_elimination(rows, targets, num_variables):
    """Exact sparse elimination, keeping a short linear proof for each pivot."""
    basis = {}
    for index, (left, right) in enumerate(zip(rows, targets)):
        row = {i: Fraction(value) for i, value in left.items()}
        combination = {index: Fraction(1)}
        while row:
            pivot = min(row)
            factor = row[pivot]
            if pivot not in basis:
                basis[pivot] = (
                    {i: value / factor for i, value in row.items()}, right / factor,
                    {i: value / factor for i, value in combination.items()},
                )
                break
            old_row, old_right, old_combination = basis[pivot]
            subtract(row, old_row, factor)
            subtract(combination, old_combination, factor)
            right -= factor * old_right
        else:
            if right:
                return {"separator": [[i, str(value)] for i, value in sorted(combination.items())]}
        # The assignments left free become zero in the particular solution.
    vector = [Fraction(0)] * num_variables
    for pivot in sorted(basis, reverse=True):
        row, right, _ = basis[pivot]
        vector[pivot] = right - sum(value * vector[i] for i, value in row.items() if i != pivot)
    return {"particular_solution": list(map(str, vector)), "rank": len(basis)}


def verify(certificate, setup):
    representatives, rows, targets, _ = setup
    if "separator" in certificate:
        total = {}
        rhs = Fraction(0)
        for row, factor in certificate["separator"]:
            coefficient = Fraction(factor)
            if type(row) is not int or not 0 <= row < len(rows):
                raise ValueError("Invalid equation in separator")
            subtract(total, rows[row], -coefficient)
            rhs += coefficient * targets[row]
        if total or not rhs:
            raise ValueError("The separator does not imply a contradiction")
        return {"verified": True, "consistent": False, "equations_in_separator": len(certificate["separator"]),
                "contradiction": str(rhs)}
    vector = list(map(Fraction, certificate["particular_solution"]))
    if len(vector) != len(representatives) or any(
        sum(value * vector[i] for i, value in row.items()) != b
        for row, b in zip(rows, targets)
    ):
        raise ValueError("The particular solution fails an equation")
    return {"verified": True, "consistent": True, "variables": len(vector),
            "equations": len(rows), "reported_elimination_rank": certificate["rank"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--find", type=Path)
    mode.add_argument("--verify", type=Path)
    args = parser.parse_args()
    setup = equations()
    if args.verify:
        certificate = json.loads(args.verify.read_text())
    else:
        representatives, rows, targets, _ = setup
        certificate = row_elimination(rows, targets, len(representatives))
        args.find.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps(verify(certificate, setup), sort_keys=True))


if __name__ == "__main__":
    main()
