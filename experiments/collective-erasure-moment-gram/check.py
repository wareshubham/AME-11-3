"""Check the shared multi-erasure Gram on two archived exact witnesses."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
import gzip
from itertools import combinations, permutations
import json
from math import prod
from pathlib import Path
import sys


@cache
def node(cut, p, q):
    from search import group, reduce_word

    if p+q == 0:
        return (), Q(1)
    a, b, c = cut
    r = p+q
    identity = tuple(range(r))
    forward = identity[1:] + identity[:1]
    backward = identity[-1:] + identity[:-1]
    if q:
        added = identity[:p] + identity[p+1:] + identity[p:p+1]
    else:
        added = identity
    index = group(r)[1]
    word = [index[forward]]*a + [index[backward]]*b
    word += [index[added]] + [0]*(c-1)
    key, exponent = reduce_word(r, tuple(sorted(word)))
    return key, Q(3)**(b*p + 5*q - a-b-bool(q)-exponent)


def moment(values, cut, p, q=0):
    key, coefficient = node(cut, p, q)
    return coefficient*values[key]


def keyed(artifact):
    return {(): Q(1), **{(k, tuple(word)): Q(v) for (k, word), v in artifact["assignment"]}}


def gram(a, moments, mixed):
    mu, _, t3, t4, t5, t6 = moments[1:]
    n = a+5
    m = a if a<5 else 10
    k1, k2 = (Q(3)**(10-n-r-min(n-r, 11-n+r)) for r in (1, 2))
    z = m*(k1-mu**2)
    g = z+m*(m-1)*(k2-mu**2)
    u = m*(mixed/3-mu*t3)
    return [
        [Q(1,3)-mu**2, t3-mu/3, t4-mu*t3, z],
        [t3-mu/3, t4-Q(1,9), t5-t3/3, Q()],
        [t4-mu*t3, t5-t3/3, t6-t3**2, u],
        [z, Q(), u, g],
    ]


def raw_gram(a, moments, mixed):
    """Project from I, X, X², X³ and each individually erased matrix."""
    d = 3**(a+5)
    m = a if a<5 else 10
    mat = [[moments[i+j] for j in range(4)] + [val]*m
           for i, val in enumerate((moments[1], Q(0), moments[1]/3, mixed/3))]
    for r in (1, 2):
        reduced = d//3**r
        purity = Q(1, min(reduced, 3**11//reduced))
        erased = Q(243**2, 3**(2*r)*reduced)*purity
        if r == 1:
            mat[1][4:] = [erased]*m
        for i in range(m):
            if r == 1:
                mat.append([mat[j][4+i] for j in range(4)] + [erased]*m)
            else:
                for j in range(m):
                    if i != j:
                        mat[4+i][4+j] = erased
    coeffs = [
        [-moments[1], 1, 0, 0] + [0]*m,
        [-Q(1,3), 0, 1, 0] + [0]*m,
        [-moments[3], 0, 0, 1] + [0]*m,
        [-m*moments[1], 0, 0, 0] + [1]*m,
    ]
    return [[sum(l*mat[i][j]*r for i, l in enumerate(left)
                 for j, r in enumerate(right)) for right in coeffs] for left in coeffs]


def determinant(M):
    n = len(M)
    return sum((-1)**sum(i>j for i,j in combinations(p, 2))
               * prod(M[i][p[i]] for i in range(n))
               for p in permutations(range(n)))


def review(values, grid=None):
    rows = []
    for a in range(2, 6):
        parent = a, 5, 6-a
        child = a-1, 5, 7-a
        moments = [moment(values, parent, p) for p in range(7)]
        mixed = moment(values, child, 1, 3)
        assert moments[:3] == [1, Q(1,3**a), Q(1,3)]
        if grid is not None:
            masses, cells = grid
            assert moments == [sum(w*y**p for y,w in masses[parent].items()) for p in range(7)]
            positive = cells[child, 0]
            assert mixed == sum(w*x*y**3 for x,y,w in positive)
            by_x = defaultdict(lambda: [Q(), Q(), Q()])
            by_y = defaultdict(Q)
            for x,y,w in positive:
                assert w > 0 and -1 <= x <= 1 and -1 <= y <= 1
                by_y[y] += w
                for i in range(3):
                    by_x[x][i] += w*y**i
            assert dict(by_y) == masses[parent]
            assert set(by_x) == masses[child].keys()
            for x, (w, first, second) in by_x.items():
                assert w == masses[child][x] and first == w*x/3 and second == w/3
        M = gram(a, moments, mixed)
        assert M == raw_gram(a, moments, mixed)
        minima = {}
        failures = []
        for size in range(1, 5):
            tested = []
            for index in combinations(range(4), size):
                sub = [[M[i][j] for j in index] for i in index]
                det = determinant(sub)
                if det < 0:
                    failures.append([index, str(det)])
                tested.append(det)
            minima[size] = (min(tested) > 0) - (min(tested) < 0)
        rows.append(dict(parent=parent, minimum_signs=minima, failures=failures))
    return rows


def main():
    root, out = map(Path, sys.argv[1:])
    sys.path.insert(0, str(root.resolve() / "handovers/six-copy-contractions"))
    src = root/"experiments/nested-partial-transpose"
    fits = json.loads((src/"fit.json").read_text())
    grid = json.loads(gzip.decompress((src/"coupling-flat-24.json.gz").read_bytes()))
    masses = defaultdict(dict)
    cells = defaultdict(list)
    for cut, y, w in grid["marginals"]:
        assert Q(y) not in masses[tuple(cut)]
        masses[tuple(cut)][Q(y)] = Q(w)
    for cut, arm, x, y, w in grid["cells"]:
        cells[tuple(cut), arm].append((Q(x), Q(y), Q(w)))
    result = {
        "matrix": review(keyed(fits)),
        "grid": review(keyed(grid), (masses, cells)),
    }
    out.write_text(json.dumps(result, indent=2) + "\n")
    print({label: [row["parent"] for row in rows if row["failures"]]
           for label,rows in result.items()})


if __name__ == "__main__":
    main()
