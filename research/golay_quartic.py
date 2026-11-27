"""Test translated rectangle differences on two-dimensional message planes."""
from itertools import combinations, combinations_with_replacement, product
import numpy as np
from golay_even_phase import main as even_kernel


def main():
    m, words, phase = even_kernel()
    powers = 3**np.arange(5, -1, -1)
    grid = np.array(list(product(range(3), repeat=2)))
    corrections = np.array(list(product(range(3), repeat=3)))
    linear = np.column_stack((np.ones(9, dtype=int), grid)) @ corrections.T
    offsets = []
    linear_rows = []
    monomials = list(combinations_with_replacement(range(6), 2))
    for cut in combinations(range(11), 5):
        other = sorted(set(range(11)) - set(cut))
        d = m[~words[:, other].any(axis=1)]
        if len(d) == 1:
            continue
        e = m[~words[:, list(cut)].any(axis=1)][1]
        d = d[1]
        full = sum(a*b*phase[((m+a*d+b*e) % 3) @ powers]
                   for a, b in product((-1, 1), repeat=2)) % 3
        offsets.append(full)
        linear_rows.append([4*(d[i]*e[j]+e[i]*d[j]) for i, j in monomials])
        for axes in combinations(range(6), 2):
            x = np.zeros((9, 6), dtype=int)
            x[:, list(axes)] = grid
            delta = sum(a*b*phase[((x+a*d+b*e) % 3) @ powers]
                        for a, b in product((-1, 1), repeat=2)) % 3
            if np.all(np.any((delta[:, None]+linear) % 3 == 0, axis=0)):
                print("obstructed cut", cut, "directions", d.tolist(), e.tolist(),
                      "axes", axes, "difference table", delta.tolist())
                return
    print("No plane obstruction found")
    if any(np.any(row != row[0]) for row in offsets):
        return
    offset = np.array([row[0] for row in offsets])
    matrix = np.array(linear_rows) % 3
    reduced = matrix.copy()
    columns = []
    for j in range(len(monomials)):
        i = len(columns)
        pivots = np.flatnonzero(reduced[i:, j])
        if len(pivots):
            k = i + pivots[0]
            reduced[[i,k]] = reduced[[k,i]]
            reduced[i+1:] = (reduced[i+1:] - reduced[i+1:, j, None]*reduced[i, j]*reduced[i]) % 3
            columns.append(j)
    print("quadratic image rank", len(columns))
    count = 0
    for coeff in product(range(3), repeat=len(columns)):
        if np.all((offset + matrix[:,columns] @ coeff) % 3):
            if count == 0:
                print("first coefficients", list(zip([monomials[j] for j in columns], coeff)))
            count += 1
    print("full-support mixed-difference vectors", count)


if __name__ == "__main__":
    main()
