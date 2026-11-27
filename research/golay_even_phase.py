"""Rank over F3 of the necessary plane relations on even phase exponents."""
from itertools import combinations, product
import numpy as np


def code(messages):
    for coeff in product(range(3), repeat=5):
        g = np.array((*coeff, 1))
        generator = np.array([np.pad(g, (i, 5-i)) for i in range(6)])
        words = messages @ generator % 3
        if np.min(np.count_nonzero(words[1:], axis=1)) == 5:
            return g, words
    raise ArithmeticError("no generator")


def main():
    m = np.array(list(product(range(3), repeat=6)))
    powers = 3**np.arange(5, -1, -1)
    g, words = code(m)
    inverse = ((-m) % 3) @ powers
    _, orbit = np.unique(np.minimum(np.arange(len(m)), inverse), return_inverse=True)
    rows = []
    blocks = 0
    for cut in combinations(range(11), 5):
        side = list(cut)
        other = sorted(set(range(11))-set(side))
        d = m[~words[:, other].any(axis=1)]
        e = m[~words[:, side].any(axis=1)]
        assert len(e) == 3 and len(d) in (1, 3)
        if len(d) == 1:
            continue
        blocks += 1
        plane = (d[:, None, :] + e[None, :, :]) % 3
        translated = ((m[:, None, None, :] + plane) % 3) @ powers
        for square in translated[translated.min(axis=(1, 2)) == np.arange(len(m))]:
            for table in (orbit[square], orbit[square].T):
                for i in (1, 2):
                    row = np.zeros(orbit.max()+1, dtype=np.int8)
                    np.add.at(row, table[0], 1)
                    np.add.at(row, table[i], -1)
                    rows.append(row % 3)
    matrix = np.array(rows)
    pivcols = []
    rank = 0
    for j in range(matrix.shape[1]):
        pivots = np.flatnonzero(matrix[rank:, j])
        if not len(pivots):
            continue
        k = rank + pivots[0]
        matrix[[rank,k]] = matrix[[k,rank]]
        pivot = matrix[rank] * matrix[rank,j] % 3
        tail = matrix[rank+1:]
        # Only nonzero entries of the active column require elimination.
        indices = np.flatnonzero(tail[:, j])
        tail[indices] = (tail[indices] - tail[indices, j, None]*pivot) % 3
        pivcols.append(j)
        rank += 1
    print("generator", g.tolist(), "interacting cuts", blocks, "matrix", matrix.shape,
          "rank", rank, "nullity", matrix.shape[1]-rank)
    # Interpolate the nullspace basis in the reduced monomials on F3^6.
    # Rows of inv_eval give the coefficients of 1,x,x^2 from values at 0,1,2.
    inv_eval = np.array([[1, 0, 0], [0, 2, 1], [2, 2, 2]])
    degrees = []
    representative = None
    for free in sorted(set(range(matrix.shape[1])) - set(pivcols)):
        v = np.zeros(matrix.shape[1], dtype=int)
        v[free] = 1
        for i in reversed(range(rank)):
            j = pivcols[i]
            v[j] = -matrix[i,j] * (matrix[i] @ v) % 3
        assert np.all(np.array(rows) @ v % 3 == 0)
        coeff = v[orbit].reshape((3,)*6)
        for axis in range(6):
            coeff = np.moveaxis(np.tensordot(inv_eval, coeff, axes=(1, axis)), 0, axis) % 3
        degrees.append(int(np.max(np.argwhere(coeff).sum(axis=1))))
        if degrees[-1] == 4 and representative is None:
            representative = v[orbit]
    print("largest reduced polynomial degree in kernel", max(degrees))
    return m, words, representative



if __name__ == "__main__":
    main()
