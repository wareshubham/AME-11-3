"""Generate exact real moment constraints for the unrestricted AME equations."""

import argparse
from itertools import chain, combinations, combinations_with_replacement
import json
from math import comb, prod

from verify_marginal_sos import Marginals, control as sos_control


def monomials(variables, degree):
    for power in range(degree + 1):
        yield from combinations_with_replacement(range(variables), power)


def constraints(model, level):
    """Yield sparse coefficient rows; the empty monomial is the constant moment."""
    yield {(): 1}, 1
    k = model.sites // 2
    coordinates = model.dimension**k
    marginals = ([list(cut), i, j, part] for cut in combinations(range(model.sites), k)
                 for i in range(coordinates) for j in range(i, coordinates)
                 for part in (("real",) if i == j else ("real", "imag")))
    for specification in chain((["norm"],), marginals):
        equation = model.equation(specification)
        for word in monomials(model.variables, 2 * level - 2):
            yield {tuple(sorted(term + word)): value for term, value in equation.items()}, 0


def moment_matrix(model, level):
    """Yield upper triangle entries as (row index, column index, moment key)."""
    index = tuple(monomials(model.variables, level))
    for i, a in enumerate(index):
        for j in range(i, len(index)):
            yield i, j, tuple(sorted(a + index[j]))


def size(model, level):
    matrix_order = comb(model.variables + level, level)
    moments = comb(model.variables + 2 * level, 2 * level)
    marginal_coordinates = comb(model.sites, model.sites // 2) * model.dimension**(2 * (model.sites // 2))
    equalities = 1 + (1 + marginal_coordinates) * comb(model.variables + 2 * level - 2, 2 * level - 2)
    return {"level": level, "real_variables": model.variables, "moment_variables": moments,
            "matrix_order": matrix_order, "upper_triangle_entries": matrix_order * (matrix_order + 1) // 2,
            "equation_rows_before_elimination": equalities}


def isotropic_level_one(model):
    """Certify the level-one functional with second moments I / real_variables."""
    from fractions import Fraction as Q

    variables = model.variables
    k = model.sites // 2

    def second_moment(term):
        if not term:
            return Q(1)
        if len(term) == 2 and term[0] == term[1]:
            return Q(1, variables)
        return Q(0)

    # Every balanced diagonal repeats the same complement count. Distinct
    # row words give distinct variables in each real and imaginary product.
    cut = list(range(k))
    specifications = (["norm"], [cut, 0, 0, "real"], [cut, 0, 1, "real"], [cut, 0, 1, "imag"])
    for spec in specifications:
        if sum(value * second_moment(term) for term, value in model.equation(spec).items()):
            raise ValueError("Isotropic moments fail a marginal equation")
    return {"minimum_psd_diagonal": str(Q(1, variables)), "verified": True}


def bell_control():
    from fractions import Fraction as Q

    model = Marginals(2, 2)
    point = [Q(1, 2), Q(1, 2), Q(0), Q(0), Q(0), Q(0), Q(1, 2), Q(1, 2)]
    checked = []
    for level in (1, 2, 3):
        data = size(model, level)
        count = 0
        for row, target in constraints(model, level):
            value = sum(c * prod(point[index] for index in term) for term, c in row.items())
            if value != target:
                raise ValueError("An exact Bell state failed a hierarchy equation")
            count += 1
        if count != data["equation_rows_before_elimination"]:
            raise ValueError("The hierarchy row count differs")
        basis = [prod(point[index] for index in term) for term in monomials(model.variables, level)]
        entries = 0
        for i, j, term in moment_matrix(model, level):
            if prod(point[index] for index in term) != basis[i] * basis[j]:
                raise ValueError("The Bell moment matrix is not its exact rank-one Gram")
            entries += 1
        if entries != data["upper_triangle_entries"]:
            raise ValueError("The moment matrix entry count differs")
        checked.append(data)
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sites", type=int, default=11)
    parser.add_argument("--dimension", type=int, default=3)
    parser.add_argument("--levels", nargs="+", type=int, default=[1, 2, 3])
    parser.add_argument("--control", action="store_true")
    args = parser.parse_args()
    if any(level < 1 for level in args.levels):
        parser.error("Moment levels must be at least one")
    if args.control:
        print(json.dumps({"bell_moment_controls": bell_control(), "four_qubit_refutation": sos_control(),
                          "ame113_level_one": isotropic_level_one(Marginals(11, 3))}, indent=2))
    else:
        model = Marginals(args.sites, args.dimension)
        print(json.dumps([size(model, level) for level in args.levels], indent=2))


if __name__ == "__main__":
    main()
