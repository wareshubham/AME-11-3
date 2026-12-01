"""Exact fourth-moment increments conditioned on the preceding Haar qutrits."""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb, isqrt

from four_copy_paired_swaps import per_swap_word
from four_copy_postselection import Row, sign_shapes


def first_increment_bounds(k, difference):
    """Combine the single-qutrit and tensor-product estimates."""
    local_fourth = Q(12, 5)
    cube_sq = Q(8, 25) * local_fourth**(k-1) * difference**3
    scale = 10**9
    scaled = cube_sq * scale**2
    root = isqrt(scaled.numerator // scaled.denominator)
    cube = Q(root + (root**2 < scaled), scale)
    lower = max(Q(11, 2)*difference, 6*difference-4*cube+difference**2)
    upper = min(Q(44, 5)*difference, 6*difference+4*cube+local_fourth**k*difference**2)
    return lower, upper


def conditional_moment_bounds(n, order, overlap_cap):
    shapes = sign_shapes(n, per_swap_word(n))
    previous = Q(1)
    for k in range(order+1, n+1):
        second = Q(3, 4)**k * sum(Q(comb(k, j), 3**min(j,n-j)) for j in range(k+1))
        difference = second-previous
        if difference < 0:
            raise ValueError("Nonmonotone second moments")
        previous = second
        b = 3**(k-1) * min(Q(1, 3**min(k-1,n-k+1)), 3**(n-k+1)*overlap_cap)
        if k == order+1:
            low, high = first_increment_bounds(k, difference)
        else:
            low, high = 11*difference**2, Q(44, 5)*b**2*difference
        # The exchange feature counts both representatives.
        coefficient = Q(81,15)**k / (2*comb(n,k))
        previous_coefficient = Q(81,15)**(k-1) / (2*comb(n,k-1))
        sparse = {(k, r): coefficient for r in shapes if r[0] >= k}
        sparse.update({(k-1,r): -previous_coefficient for r in shapes if r[0] >= k-1})
        yield Row("conditional_moment_lower", (k,), {key:-value for key,value in sparse.items()}, -low)
        yield Row("conditional_moment_upper", (k,), sparse, high)


def audit_conditional_moments(rows, features):
    failures = []
    for row in rows:
        lhs = sum(value * features.get(key, 0) for key, value in row.coefficients.items())
        if lhs > row.rhs:
            failures.append({"family": row.family, "sites": row.label[0],
                             "rhs": str(row.rhs), "excess": str(lhs-row.rhs)})
    return failures
