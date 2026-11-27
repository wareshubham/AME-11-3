"""Exact local swap tests on positive differences of AME marginal projectors."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
import json


def marginal_overlap(sites, dimension, left, right, swapped, purity):
    """Overlap of the reductions to swapped sites of two lifted marginals."""
    outside = sites & ~swapped
    identity_sites = (
        (outside & ~left).bit_count()
        + (outside & ~right).bit_count()
        + (swapped & ~(left | right)).bit_count()
    )
    return dimension**identity_sites * purity(swapped & left & right)


def swap_transform(moments):
    """Return local swap-projector expectations in antisymmetric-mask order."""
    coefficients = list(moments)
    stride = 1
    while stride < len(coefficients):
        for start in range(0, len(coefficients), 2 * stride):
            for lo in range(start, start + stride):
                hi = lo + stride
                even, odd = coefficients[lo], coefficients[hi]
                coefficients[lo], coefficients[hi] = even + odd, even - odd
        stride *= 2
    return [value / len(coefficients) for value in coefficients]


def direct_swap_moment(left, right, swapped):
    """Contract two sparse two-qutrit matrices against an explicit basis swap."""
    value = Fraction(0)
    for i, j in product(product(range(3), repeat=2), repeat=2):
        out_i = tuple(j[k] if swapped & (1 << k) else i[k] for k in range(2))
        out_j = tuple(i[k] if swapped & (1 << k) else j[k] for k in range(2))
        value += left.get((i, out_i), 0) * right.get((j, out_j), 0)
    return value


def check_controls():
    controls = {
        "product": [
            {((0, 0), (0, 0)): Fraction(1)},
            {((0, j), (0, j)): Fraction(1) for j in range(3)},
            {((i, 0), (i, 0)): Fraction(1) for i in range(3)},
            {(i, i): Fraction(1) for i in product(range(3), repeat=2)},
        ],
        "bell": [
            {((i, i), (j, j)): Fraction(1, 3) for i, j in product(range(3), repeat=2)},
            {(i, i): Fraction(1, 3) for i in product(range(3), repeat=2)},
            {(i, i): Fraction(1, 3) for i in product(range(3), repeat=2)},
            {(i, i): Fraction(1) for i in product(range(3), repeat=2)},
        ],
    }
    checks = {}
    for name, matrices in controls.items():
        def purity(mask):
            return Fraction(1, 3 if name == "bell" and mask in (1, 2) else 1)

        supports = dict(zip((3, 1, 2, 0), matrices))
        count = 0
        for left, right in combinations_with_replacement(supports, 2):
            moments = []
            for swapped in range(4):
                formula = marginal_overlap(3, 3, left, right, swapped, purity)
                direct = direct_swap_moment(supports[left], supports[right], swapped)
                if formula != direct:
                    raise ArithmeticError(f"{name} overlap failed for {left}, {right}, {swapped}")
                moments.append(direct)
                count += 1
            coefficients = swap_transform(moments)
            for mask, coefficient in enumerate(coefficients):
                by_sign = sum(
                    (-1)**((mask & swapped).bit_count()) * moment
                    for swapped, moment in enumerate(moments)
                ) / 4
                if coefficient != by_sign or coefficient < 0:
                    raise ArithmeticError(f"{name} swap transform failed")
        checks[name] = count
    return checks


def run():
    controls = check_controls()
    sites = (1 << 7) - 1

    def purity(mask):
        size = mask.bit_count()
        return Fraction(1, 3**min(size, 11 - size))

    p = [(sites, 81)]
    q = [[(sites ^ (1 << i), 243)] for i in range(7)]
    operators = {"P": p}
    for i, qi in enumerate(q, 1):
        operators[f"Q{i}-P"] = qi + [(sites, -81)]
        operators[f"I-Q{i}"] = [(0, 1), (qi[0][0], -243)]

    def overlap(left, right, swapped):
        return sum(
            factor_l * factor_r * marginal_overlap(sites, 3, mask_l, mask_r, swapped, purity)
            for mask_l, factor_l in left
            for mask_r, factor_r in right
        )

    if (
        overlap(p, p, 0) != 81**2
        or any(overlap(qi, qi, 0) != 729**2 for qi in q)
        or any(overlap(qi, qj, sites) != 243 for i, qi in enumerate(q) for qj in q[i + 1:])
    ):
        raise ArithmeticError("AME projector rank or overlap anchor failed")

    negatives = []
    minimum = None
    counts = {"negative": 0, "zero": 0, "positive": 0}
    for left, right in combinations_with_replacement(operators, 2):
        moments = [overlap(operators[left], operators[right], mask) for mask in range(sites + 1)]
        coefficients = swap_transform(moments)
        if sum(coefficients) != moments[0]:
            raise ArithmeticError(f"Swap coefficients do not sum to trace product for {left}, {right}")
        for mask, value in enumerate(coefficients):
            counts["negative" if value < 0 else "positive" if value > 0 else "zero"] += 1
            if value < 0 or minimum is None or value < minimum[0]:
                entry = {
                    "pair": [left, right],
                    "antisymmetric_sites": [i + 1 for i in range(7) if mask & (1 << i)],
                    "value": str(value),
                }
                if value < 0:
                    negatives.append(entry)
                if minimum is None or value < minimum[0]:
                    minimum = (value, entry)
    return {
        "direct_overlap_control_checks": controls,
        "anchors": {"trace_P": 81, "trace_Q": 729, "distinct_Q_overlap": 243},
        "projector_pairs": len(operators) * (len(operators) + 1) // 2,
        "counts": counts,
        "minimum": minimum[1],
        "negative_coefficients": negatives,
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
