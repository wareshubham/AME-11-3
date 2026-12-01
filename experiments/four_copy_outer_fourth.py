"""The outer partial-transpose fourth moment as an exact paired-swap statistic."""

from fractions import Fraction as Q
from math import comb

from four_copy_paired_swaps import collapse
from four_copy_postselection import Row


OUTER_FOURTH = ("balanced_trace_total", (4, 5))
OUTER_FOURTH_DENOMINATOR = 3 * 11 * comb(10, 5)


def signed_subset_mean(sites, mixed):
    remaining = sites - 1
    half = remaining // 2
    return Q(sum((-1)**j * comb(mixed, j) * comb(remaining - mixed, half - j)
                 for j in range(max(0, half - (remaining - mixed)), min(half, mixed) + 1)),
             sites * comb(remaining, half))


def outer_fourth_cell(count):
    """Unscaled fourth-moment contribution per unit of detailed orbit mass."""
    weight = count[0] - count[1] + count[4] - count[5] + count[6]
    if not weight:
        return Q(0)
    _, minus_plus, plus_minus, _ = collapse(count, 1)
    return weight * signed_subset_mean(sum(count), minus_plus + plus_minus)


def outer_fourth_aggregate_cell(count):
    """Use the exact two-thirds conditional proportion of outcome 5 within --."""
    _, minus_plus, plus_minus, both_minus = collapse(count, 1)
    weight = count[0] - count[1] + count[4] - Q(both_minus, 3)
    if not weight:
        return Q(0)
    return weight * signed_subset_mean(sum(count), minus_plus + plus_minus)


def audit_outer_fourth(masses):
    """Audit the rational bound and give an outward rational enclosure."""
    value = sum(weight * outer_fourth_aggregate_cell(count) for count, weight in masses.items()) * 243**2
    scale = 10**12
    lower = value.numerator * scale // value.denominator
    upper = -(-value.numerator * scale // value.denominator)
    verdict = "below" if value < Q(1, 6) else "above" if value > Q(1, 3) else "within"
    return {"lower_enclosure": str(Q(lower, scale)), "upper_enclosure": str(Q(upper, scale)),
            "verdict": verdict}


def outer_fourth_aggregate_bounds():
    scale = Q(243**2, OUTER_FOURTH_DENOMINATOR)
    return [
        Row("balanced_outer_fourth_lower", (), {OUTER_FOURTH: -scale}, -Q(1, 6)),
        Row("balanced_outer_fourth_upper", (), {OUTER_FOURTH: scale}, Q(1, 3)),
    ]
