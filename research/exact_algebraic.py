"""Verify all balanced marginals over a specified real number field with i adjoined."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path

from sympy import Poly, QQ, Symbol
from sympy.polys.rings import ring


def rational(value):
    if type(value) not in (int, str):
        raise ValueError("Rational coefficients must be integers or strings")
    return QQ(value)


class RealNumberField:
    def __init__(self, polynomial, interval):
        self.ring, self.alpha = ring("x", QQ)
        self.modulus = self.polynomial(polynomial)
        lower, upper = map(rational, interval)
        defining = Poly(self.modulus.as_expr(), Symbol("x"), domain=QQ)
        if defining.degree() < 1 or not defining.is_irreducible:
            raise ValueError("The defining polynomial must be irreducible over Q")
        if (lower >= upper or defining.eval(lower) == 0 or defining.eval(upper) == 0
                or defining.count_roots(lower, upper) != 1):
            raise ValueError("The interval endpoints must enclose exactly one real root")

    def polynomial(self, coefficients):
        if not isinstance(coefficients, list):
            raise ValueError("A coefficient polynomial must be an array in increasing degree")
        return self.ring.from_dict({(i,): rational(c) for i, c in enumerate(coefficients)})

    def complex_value(self, pair):
        real, imaginary = pair
        return tuple(self.polynomial(part).rem(self.modulus) for part in (real, imaginary))

    def add_gram_entry(self, entry, left, right):
        a, b = left
        c, d = right
        # The generator is real in the specified embedding. Conjugation acts on i.
        return ((entry[0] + a * c + b * d).rem(self.modulus),
                (entry[1] + b * c - a * d).rem(self.modulus))


def verify(document):
    n, d = document["sites"], document["dimension"]
    if type(n) is not int or type(d) is not int or n < 2 or not 2 <= d <= 10:
        raise ValueError("Expected at least two sites and a local dimension from 2 to 10")
    field = RealNumberField(document["minimal_polynomial"], document["isolating_interval"])
    zero = (field.ring.zero, field.ring.zero)
    amplitudes = {}
    norm = field.ring.zero
    for label, value in document["amplitudes"].items():
        if len(label) != n or any(symbol not in "0123456789"[:d] for symbol in label):
            raise ValueError(f"Invalid basis label {label!r}")
        amplitude = field.complex_value(value)
        if amplitude != zero:
            amplitudes[label] = amplitude
            norm += field.add_gram_entry(zero, amplitude, amplitude)[0]
    if not norm:
        raise ValueError("The state has zero norm")

    size = d ** (n // 2)
    checked = 0
    for cut in combinations(range(n), n // 2):
        complement = tuple(site for site in range(n) if site not in cut)
        groups = defaultdict(list)
        for label, amplitude in amplitudes.items():
            row = tuple(label[site] for site in cut)
            column = tuple(label[site] for site in complement)
            groups[column].append((row, amplitude))
        gram = defaultdict(lambda: zero)
        for entries in groups.values():
            entries.sort()
            # Hermiticity fixes the other half of the Gram matrix.
            for index, (row, left) in enumerate(entries):
                for other, right in entries[index:]:
                    key = row, other
                    gram[key] = field.add_gram_entry(gram[key], left, right)
        diagonals = 0
        for (row, other), value in gram.items():
            if row == other:
                diagonals += 1
                valid = (size * value[0], size * value[1]) == (norm, zero[1])
            else:
                valid = value == zero
            if not valid:
                return {"certified": False, "failed_cut": list(cut), "checked_cuts": checked,
                        "row": "".join(row), "column": "".join(other)}
        if diagonals != size:
            return {"certified": False, "failed_cut": list(cut), "checked_cuts": checked,
                    "missing_diagonal_entries": size - diagonals}
        checked += 1
    return {"certified": True, "cut_count": checked,
            "norm_squared": [str(norm.get((i,), QQ.zero)) for i in range(norm.degree() + 1)]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        result = verify(json.loads(args.certificate.read_text()))
    except (TypeError, ValueError, KeyError, ArithmeticError) as error:
        parser.error(str(error))
    print(json.dumps(result))
    return 0 if result["certified"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
