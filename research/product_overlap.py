"""Exact polynomial majorants and matching Hamming-shell distribution."""
from fractions import Fraction
from itertools import combinations
from math import comb, prod


def expectation(function):
    return sum(Fraction(comb(11, d)*2**d, 3**11)*function(d) for d in range(12))


def polynomial(roots, d):
    return Fraction(prod(r-d for r in roots), prod(roots))


def main():
    bounds = []
    for roots in combinations(range(1, 12), 5):
        if all(polynomial(roots, d) >= 0 for d in range(12)):
            bounds.append((expectation(lambda d: polynomial(roots, d)), roots))
    bound, roots = min(bounds)
    nodes = (0, *roots)
    masses = {j: expectation(lambda d: prod(Fraction(d-k, j-k) for k in nodes if k != j))
              for j in nodes}
    assert min(masses.values()) >= 0 and masses[0] == bound
    for k in range(6):
        assert sum(p*comb(j, k) for j, p in masses.items()) == comb(11, k)*Fraction(2, 3)**k
    print("point mass bound", bound, "roots", roots)
    print("matching shell masses", {j: str(p) for j, p in masses.items()})


if __name__ == "__main__":
    main()
