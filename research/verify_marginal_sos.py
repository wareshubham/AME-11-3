"""Verify an exact sparse real sum-of-squares refutation of pure AME existence.

The certificate represents -1 as a sum of nonnegative rational multiples
of squares plus polynomial multiples of the marginal and normalization
equations. Polynomials are lists of [rational_coefficient, variable_indices].
Variable 2*a is the real part of basis amplitude a, and 2*a+1 is the
imaginary part. Repeated indices represent powers.
"""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path


def accumulate(result, polynomial, scalar):
    for monomial, coefficient in polynomial.items():
        total = result[monomial] + scalar * coefficient
        if total:
            result[monomial] = total
        elif monomial in result:
            del result[monomial]


def multiply(left, right):
    result = defaultdict(Q)
    for first, a in left.items():
        for second, b in right.items():
            term = tuple(sorted(first + second))
            result[term] += a * b
    return {term: value for term, value in result.items() if value}


def polynomial(terms, variables, max_degree):
    result = {}
    for value, monomial in terms:
        if len(monomial) > max_degree or any(type(i) is not int or not 0 <= i < variables for i in monomial):
            raise ValueError("Invalid monomial")
        term = tuple(sorted(monomial))
        if term in result:
            raise ValueError("Duplicate monomial")
        if type(value) not in (int, str):
            raise ValueError("Use exact rational coefficients")
        coefficient = Q(value)
        if coefficient:
            result[term] = coefficient
    return result


def pack(terms):
    return [[str(value), list(term)] for term, value in sorted(terms.items()) if value]


class Marginals:
    def __init__(self, sites, dimension):
        if type(sites) is not int or type(dimension) is not int or sites < 2 or dimension < 2:
            raise ValueError("Invalid state dimensions")
        self.sites, self.dimension = sites, dimension
        self.variables = 2 * dimension**sites
        self.powers = [dimension**(sites - 1 - i) for i in range(sites)]

    def norm_squared(self):
        return {(i, i): Q(1) for i in range(self.variables)}

    def digits(self, number, length):
        for power in range(length - 1, -1, -1):
            yield number // self.dimension**power % self.dimension

    def marginal(self, cut, row, column, part):
        if (tuple(sorted(set(cut))) != tuple(cut) or len(cut) > self.sites // 2
                or any(type(i) is not int or not 0 <= i < self.sites for i in cut)):
            raise ValueError("The cut must be sorted, unique and no larger than half the sites")
        size = self.dimension**len(cut)
        if (type(row) is not int or type(column) is not int or not 0 <= row <= column < size
                or part not in ("real", "imag") or (row == column and part == "imag")):
            raise ValueError("Invalid Hermitian marginal coordinate")
        other = [self.powers[i] for i in range(self.sites) if i not in cut]
        left = sum(self.powers[i] * a for i, a in zip(cut, self.digits(row, len(cut)), strict=True))
        right = sum(self.powers[i] * a for i, a in zip(cut, self.digits(column, len(cut)), strict=True))
        result = defaultdict(Q)
        for word in product(range(self.dimension), repeat=len(other)):
            position = sum(a * p for a, p in zip(word, other, strict=True))
            a, b = 2 * (position + left), 2 * (position + right)
            if part == "real":
                result[a, b] += 1
                result[a + 1, b + 1] += 1
            else:
                result[tuple(sorted((a + 1, b)))] += 1
                result[a, b + 1] -= 1
        if row == column:
            result[()] -= Q(1, size)
        return dict(result)

    def equation(self, specification):
        if specification == ["norm"]:
            return self.norm_squared() | {(): Q(-1)}
        cut, row, column, part = specification
        return self.marginal(cut, row, column, part)


def verify(certificate):
    model = Marginals(certificate["sites"], certificate["dimension"])
    degree = certificate["degree"]
    if type(degree) is not int or degree < 2 or degree % 2:
        raise ValueError("The certificate degree must be positive and even")
    result = defaultdict(Q)
    for weight, terms in certificate["squares"]:
        if type(weight) not in (int, str) or Q(weight) < 0:
            raise ValueError("Invalid square weight")
        base = polynomial(terms, model.variables, degree // 2)
        accumulate(result, multiply(base, base), Q(weight))
    for specification, terms in certificate["equalities"]:
        multiplier = polynomial(terms, model.variables, degree - 2)
        accumulate(result, multiply(multiplier, model.equation(specification)), Q(1))
    if result != {(): Q(-1)}:
        raise ValueError(f"The polynomial identity has {len(result)} surviving coefficients")
    return {"verified": True, "sites": model.sites, "dimension": model.dimension, "degree": degree,
            "squares": len(certificate["squares"]), "equalities": len(certificate["equalities"])}


def four_qubit_control():
    """Certificate from positivity of the tensor product of four antisymmetrizers."""
    model = Marginals(4, 2)
    real, imaginary = defaultdict(Q), defaultdict(Q)
    for a in range(16):
        b = 15 - a
        sign = Q((-1)**a.bit_count(), 4)
        real[tuple(sorted((2 * a, 2 * b)))] += sign
        real[tuple(sorted((2 * a + 1, 2 * b + 1)))] -= sign
        imaginary[tuple(sorted((2 * a, 2 * b + 1)))] += sign
        imaginary[tuple(sorted((2 * a + 1, 2 * b)))] += sign
    squares = [[32, pack(real)], [32, pack(imaginary)]]
    # The empty and full subsystem terms both contribute norm^4. A
    # three-site purity equals the complementary one-site purity.
    equalities = [[["norm"], pack({term: -4 * value
                                   for term, value in (model.norm_squared() | {(): Q(1)}).items()})]]
    for size, coefficient in ((1, 4), (2, -2)):
        for cut in combinations(range(4), size):
            index = list(cut)
            for row in range(2**size):
                for column in range(row, 2**size):
                    parts = ("real",) if row == column else ("real", "imag")
                    for part in parts:
                        expression = model.marginal(index, row, column, part)
                        if row == column:
                            expression[()] = Q(1, 2**size)
                        factor = coefficient if row == column else 2 * coefficient
                        equalities.append([[index, row, column, part],
                                           pack({term: factor * v for term, v in expression.items()})])
    return {"sites": 4, "dimension": 2, "degree": 4, "squares": squares, "equalities": equalities}


def control():
    from copy import deepcopy

    certificate = four_qubit_control()
    report = verify(certificate)
    for field in ("squares", "equalities"):
        corrupt = deepcopy(certificate)
        if field == "squares":
            corrupt[field][0][0] = -1
        else:
            corrupt[field].pop()
        try:
            verify(corrupt)
        except ValueError:
            continue
        raise AssertionError(f"Corrupted {field} were accepted")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--control", action="store_true")
    action.add_argument("--verify", type=Path)
    args = parser.parse_args()
    print(json.dumps(control() if args.control else verify(json.loads(args.verify.read_text())), indent=2))
