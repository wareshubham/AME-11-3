"""Integer partial-transpose contractions for two balanced qutrit controls."""
from fractions import Fraction
from itertools import permutations, product


def normalized_fourth(amplitudes):
    pairs = list(product(range(3), repeat=2))
    norm_squared = sum(weight**2 for weight in amplitudes.values())
    tensor = [[sum(amplitudes.get((i, j, b), 0) * amplitudes.get((i, a, k), 0)
                   for i in range(3)) for a, b in pairs] for j, k in pairs]
    square = [[sum(tensor[j][r] * tensor[r][k] for r in range(9))
               for k in range(9)] for j in range(9)]
    # For X = 3 rho^T, normalized trace contributes 3^4 / 9.
    return Fraction(9 * sum(value**2 for row in square for value in row), norm_squared**4)


if __name__ == "__main__":
    ghz = {(i, i, i): 1 for i in range(3)}
    antisymmetric = {p: (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
                     for p in permutations(range(3))}
    for name, state, expected in (("GHZ", ghz, Fraction(1, 3)),
                                  ("antisymmetric", antisymmetric, Fraction(1, 6))):
        actual = normalized_fourth(state)
        if actual != expected:
            raise ValueError(f"{name}: expected {expected}, got {actual}")
        print(f"{name} {actual}")
