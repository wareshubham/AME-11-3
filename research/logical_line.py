"""Exact vertex clipping for the affine plane of order three."""
from fractions import Fraction
from itertools import product


def vertices():
    active = {}
    for columns in product(range(3), repeat=3):
        v = tuple(Fraction(int(j == columns[i]), 3) for i, j in product(range(3), repeat=2))
        active[v] = sum(1 << i for i, p in enumerate(v) if p == 0)
    # Each of the three rows has mass 1/3 throughout.
    for index, (slope, intercept) in enumerate(product(range(3), repeat=2)):
        line = [3*i + (slope*i + intercept) % 3 for i in range(3)]
        slack = {v: Fraction(1, 2) - sum(v[i] for i in line) for v in active}
        bit = 1 << (9 + index)
        clipped = {v: mask | (bit if slack[v] == 0 else 0)
                   for v, mask in active.items() if slack[v] >= 0}
        for u in (v for v in active if slack[v] < 0):
            for v in (v for v in active if slack[v] > 0):
                shared = active[u] & active[v]
                # Their minimal common face is an edge iff it has two vertices.
                if sum((m & shared) == shared for m in active.values()) != 2:
                    continue
                t = slack[v] / (slack[v] - slack[u])
                w = tuple(t*a + (1-t)*b for a, b in zip(u, v))
                clipped[w] = shared | bit
        active = clipped
    return active


if __name__ == "__main__":
    points = vertices()
    value, witness = max((sum(p*p for p in v), v) for v in points)
    print("vertices", len(points), "maximum purity", value, "witness", *witness)
    maximizers = [v for v in points if sum(p*p for p in v) == value]
    counts = set()
    for v in maximizers:
        counts.add(sum(any(sum(v[3*i + (s*i+b) % 3] for i in range(3)) != Fraction(1, 3)
                           for b in range(3)) for s in range(3)))
    print("maximizers", len(maximizers), "nonuniform slope counts", sorted(counts))
