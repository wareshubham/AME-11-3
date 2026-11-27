"""Search exact degree-four majorants of the zero-distance indicator."""

import json
from fractions import Fraction
from itertools import combinations
from math import comb, prod


def binomial_expectation(values):
    trials = len(values) - 1
    weighted_sum = sum(
        value * comb(trials, distance) * 2**distance
        for distance, value in enumerate(values)
    )
    return Fraction(weighted_sum, 3**trials)


def main():
    trials = 10
    best = None
    attempted = 0
    for first, second in combinations(range(1, trials), 2):
        if first + 1 >= second:
            continue
        roots = (first, first + 1, second, second + 1)
        values = [prod(distance - root for root in roots) for distance in range(trials + 1)]
        assert min(values) >= 0 and values[0] > 0
        attempted += 1
        bound = binomial_expectation(values) / values[0]
        candidate = (bound, roots)
        if best is None or candidate < best:
            best = candidate

    conditional_bound, roots = best
    atom_bound = conditional_bound / 3
    completions = -(-Fraction(1, 3**5) // atom_bound)
    print(json.dumps({
        "polynomials_checked": attempted,
        "roots": roots,
        "conditional_atom_bound": str(conditional_bound),
        "atom_bound": str(atom_bound),
        "minimum_completions": completions,
        "minimum_support": 3**5 * completions,
    }))


if __name__ == "__main__":
    main()
