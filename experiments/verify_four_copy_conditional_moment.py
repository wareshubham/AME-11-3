"""Check Haar moment bounds by direct simplex integration and exact AME(4,3)."""

from fractions import Fraction as Q
from math import factorial, prod

from four_copy_conditional_cauchy import cauchy_directions, cauchy_moment_bounds
from four_copy_conditional_moment import audit_conditional_moments, conditional_moment_bounds, first_increment_bounds
from four_copy_harmonic import orbit_terms
from four_copy_pair_exchange import collect_masses
from four_copy_postselection import features
from three_copy_fine_budget import compositions
from verify_four_copy_ame4 import ame4_count_law


def haar_moment(spectrum, order):
    # The squared amplitudes have the uniform probability measure on the simplex.
    return Q(2*3**order*factorial(order), factorial(order+2)) * sum(
        prod(value**power for value, power in zip(spectrum, powers, strict=True))
        for powers in compositions(order, 3)
    )


def main():
    for rank in (1, 2):
        values = (Q(1, rank),)*rank + (Q(0),)*(3-rank)
        observed = (haar_moment(values, 4)-1)/(haar_moment(values, 2)-1)
        assert observed == (Q(44, 5) if rank == 1 else Q(11, 2))
    lower, upper = first_increment_bounds(6, Q(1, 2048))
    assert Q(11, 4096) < lower <= upper < Q(11, 2560)
    rows = tuple(conditional_moment_bounds(4, 2, Q(1, 9)))
    law = features(collect_masses(ame4_count_law()), terms=orbit_terms)
    assert audit_conditional_moments(rows, law) == []
    tighter = tuple(cauchy_moment_bounds(4, 2, Q(1, 9)))
    assert audit_conditional_moments(tighter, law) == []
    assert cauchy_directions(4, 2, Q(1, 9), law) == []
    print(f"Verified the {len(tighter)} coupled increment rows on the AME(4,3) control.")
    print(f"Verified the sharp one-site constants and all {len(rows)} exact AME(4,3) control rows.")
    print(f"Six-site fourth-moment interval [{1+lower}, {1+upper}].")


if __name__ == "__main__":
    main()
