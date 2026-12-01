"""Tighten successive Haar increments using the previous fourth-moment bound."""

from fractions import Fraction as Q
from math import comb, isqrt

from four_copy_conditional_moment import conditional_moment_bounds


def upper_sqrt(value, scale=10**9):
    scaled = value * scale**2
    root = isqrt(scaled.numerator // scaled.denominator)
    return Q(root + (root**2 < scaled), scale)


def cauchy_moment_bounds(n, order, overlap_cap):
    source = iter(conditional_moment_bounds(n, order, overlap_cap))
    previous_second, previous_fourth_upper = Q(1), Q(1)
    for lower, upper in zip(source, source, strict=True):
        k, = lower.label
        second = Q(3, 4)**k * sum(Q(comb(k, j), 3**min(j, n-j)) for j in range(k+1))
        difference = second-previous_second
        fourth_upper = upper.rhs
        if k > order+1:
            m = previous_fourth_upper - 2*previous_second + 1
            if m < 0:
                raise ValueError("Inconsistent fourth-moment envelope")
            radius = upper_sqrt(m*difference/2 + m**2/16)
            center = difference + m/4
            fourth_lower = max(-lower.rhs, Q(11, 2)*max(0, center-radius))
            fourth_upper = min(upper.rhs, Q(44, 5)*(center+radius))
            yield lower._replace(family="cauchy_moment_lower", rhs=-fourth_lower)
            yield upper._replace(family="cauchy_moment_upper", rhs=fourth_upper)
        previous_second = second
        previous_fourth_upper += fourth_upper


def cauchy_directions(n, order, overlap_cap, features):
    """Return exact separating directions using the candidate's actual previous moment."""
    source = iter(conditional_moment_bounds(n, order, overlap_cap))
    previous_second = Q(1)
    failures = []
    for lower, upper in zip(source, source, strict=True):
        k, = lower.label
        second = Q(3, 4)**k * sum(Q(comb(k, j), 3**min(j, n-j)) for j in range(k+1))
        difference = second-previous_second
        prior = -sum(value*features.get(key, 0) for key, value in upper.coefficients.items() if key[0] == k-1)
        m = prior - 2*previous_second + 1
        previous_second = second
        if m < 0:
            failures.append({"sites": k, "previous_moment_defect": str(m)})
            continue
        increment = sum(value*features.get(key, 0) for key, value in upper.coefficients.items())
        for side, limit in (("lower", Q(11, 2)), ("upper", Q(44, 5))):
            endpoint = increment/limit
            gap = endpoint-difference
            if not gap:
                continue
            t = -gap/m if m else -(1 + abs(endpoint/(4*gap))) * (1 if gap > 0 else -1)
            slope = 2*t + Q(1, 2)
            if (side == "lower" and slope <= 0) or (side == "upper" and slope >= 0):
                continue
            quadratic = t*t*m + 2*t*gap + endpoint/2
            if quadratic < 0:
                failures.append({"sites": k, "side": side, "direction": [str(t), "1"],
                                 "quadratic_form": str(quadratic)})
    return failures
