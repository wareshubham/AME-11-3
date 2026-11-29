"""Verify the commuting subgroup purity cap by active-constraint enumeration."""
from fractions import Fraction
from itertools import combinations


def solve(equations):
    matrix = [row[:] for row in equations]
    n = len(matrix)
    for i in range(n):
        pivot = next((k for k in range(i, n) if matrix[k][i]), None)
        if pivot is None:
            return None
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        for k in range(i+1, n):
            a, b = matrix[i][i], matrix[k][i]
            if b:
                matrix[k] = [a*x-b*y for x, y in zip(matrix[k], matrix[i])]
    x = [Fraction(0)]*n
    for i in reversed(range(n)):
        row = matrix[i]
        x[i] = (Fraction(row[-1])-sum(row[j]*x[j] for j in range(i+1, n))) / row[i]
    return tuple(x)


def main():
    # Variables are six times the nine cell probabilities.
    rows = [[int(j//3 == i) for j in range(9)] + [2] for i in range(3)]
    boundaries = [[int(j == i) for j in range(9)] + [0] for i in range(9)]
    lines = [[j for j in range(9) if (j%3 - a*(j//3)) % 3 == b]
             for a in range(3) for b in range(3)]
    boundaries.extend([int(j in line) for j in range(9)] + [3] for line in lines)
    feasible = set()
    for six in combinations(boundaries, 6):
        x = solve(rows + list(six))
        if x is not None and min(x) >= 0 and all(sum(x[j] for j in line) <= 3 for line in lines):
            feasible.add(x)
    maximum = max(sum(q*q for q in x)/36 for x in feasible)
    print("distinct vertices", len(feasible), "maximum purity", maximum)
    if maximum != Fraction(5, 24):
        raise ArithmeticError("purity bound disagrees")


if __name__ == "__main__":
    main()
