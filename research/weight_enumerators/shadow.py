"""Exact two-copy shadow tests for the marginal purities of an AME state."""

import json
from math import comb

from baseline import sectors


def binomial_polynomial(total, negative, positive_constant, positive_linear):
    """Coefficients of (a + bz)^(total-negative) (1-z)^negative."""
    return [
        sum(
            (-1)**j * comb(negative, j) * comb(total - negative, degree - j)
            * positive_constant**(total - negative - degree + j)
            * positive_linear**(degree - j)
            for j in range(max(0, degree - (total - negative)), min(degree, negative) + 1)
        )
        for degree in range(total + 1)
    ]


def from_swaps(n, d):
    """Numerators by number of antisymmetric sites, denominator 2^n d^floor(n/2)."""
    numerators = [0] * (n + 1)
    for swapped in range(n + 1):
        # Each swap contributes 1-z, each identity contributes 1+z.
        multiplicity = comb(n, swapped) * d**(n // 2 - min(swapped, n - swapped))
        polynomial = [multiplicity]
        for site in range(n):
            sign = -1 if site < swapped else 1
            polynomial = [
                constant + sign * linear
                for constant, linear in zip(polynomial + [0], [0] + polynomial)
            ]
        for degree, coefficient in enumerate(polynomial):
            numerators[degree] += coefficient
    return numerators


def from_sectors(n, d, lengths):
    """Transform via Huber et al. Eq. (79), with the swap normalization."""
    scaled = [0] * (n + 1)
    for weight, length in enumerate(lengths):
        # Eq. (79) indexes by the number of symmetric sites.
        polynomial = binomial_polynomial(n, weight, d - 1, d + 1)
        for degree, coefficient in enumerate(reversed(polynomial)):
            scaled[degree] += (-1)**weight * length * coefficient

    numerators = []
    for coefficient in scaled:
        numerator, remainder = divmod(coefficient, d**(n - n // 2))
        if remainder:
            raise ArithmeticError("Shadow coefficient does not have the swap denominator")
        numerators.append(numerator)
    return numerators


def check(n, d):
    lengths = sectors(n, d)
    numerators = from_swaps(n, d)
    denominator = 2**n * d**(n // 2)
    if numerators != from_sectors(n, d, lengths):
        raise ArithmeticError(f"Shadow calculations disagree for ({n}, {d})")
    if sum(numerators) != denominator or any(numerators[1::2]):
        raise ArithmeticError(f"Shadow normalization or swap parity failed for ({n}, {d})")
    return {
        "n": n,
        "d": d,
        "sectors": lengths,
        "shadow_numerators": numerators,
        "shadow_denominator": denominator,
        "negative_shadows": [i for i, value in enumerate(numerators) if value < 0],
    }


def main():
    bell = check(2, 3)
    four_qubits = check(4, 2)
    if bell["shadow_numerators"] != [8, 0, 4]:
        raise ArithmeticError("Unexpected two-qutrit Bell shadow coefficients")
    if four_qubits["shadow_numerators"][-1] != -2:
        raise ArithmeticError("Expected -1/32 all-antisymmetric four-qubit coefficient")
    print(json.dumps({
        "controls": [bell, four_qubits, check(7, 2)],
        "target": check(11, 3),
    }, indent=2))


if __name__ == "__main__":
    main()
