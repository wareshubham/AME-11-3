"""Exact replay of the joint Gram with squares of the erased child."""
from collections import defaultdict
from fractions import Fraction as Q
import gzip
from itertools import combinations, product
import json
from pathlib import Path
import sys

import numpy as np


def added_column(count, local_dim, mu, kappa, t3, c3, c4, mixed):
    z = count*(c3/local_dim**3 - mu*kappa)
    return [z, Q(), count*(mixed/local_dim**2-kappa*t3), z,
            count*(c4/local_dim**4-kappa**2)]


def partial_transpose(square):
    return square.reshape(4, 4, 4, 4).transpose(0, 3, 2, 1).reshape(16, 16)


def normalized_erase(M, i):
    n = 4
    tensor = M.reshape((2,)*(2*n))
    reduced = np.trace(tensor, axis1=i, axis2=i+n)/2
    indices = np.ix_(*([range(2)]*(2*n)))
    # Put back the i-th identity factor by tensor multiplication and permutation.
    remaining = reduced.reshape((2,)*(2*n-2))
    shape = [2]*2*n
    shape[i] = shape[i+n] = 1
    padded = remaining.reshape(shape)
    return (padded*(indices[i] == indices[i+n])).reshape(16, 16)


def control():
    amplitudes = np.array([(-1)**sum(v[i]*v[(i+1)%5] for i in range(5))
                           for v in product(range(2), repeat=5)], dtype=object).reshape((2,)*5)
    for pair in combinations(range(5), 2):
        rest = sorted(set(range(5))-set(pair))
        M = amplitudes.transpose((*pair, *rest)).reshape(4, 8)
        assert np.array_equal(M@M.T, 8*np.eye(4, dtype=int))
    identity = np.eye(16, dtype=int).astype(object)
    ket = amplitudes.reshape(16, 2)
    X = partial_transpose(ket@ket.T)*Q(1,8)
    X2 = X@X
    X3 = X2@X
    m = 2
    Y = [normalized_erase(X, i) for i in range(m)]
    assert all(np.array_equal(normalized_erase(X2, i), identity*Q(1,2)) for i in range(m))
    trace = lambda M: Q(np.trace(M))/16
    mu, t3 = trace(X), trace(X3)
    kappa = trace(Y[0]@Y[0])
    U = [y@y - kappa*identity for y in Y]
    assert all(np.array_equal(normalized_erase(u, 1-i), 0*identity) for i,u in enumerate(U))
    child = [2*y for y in Y]
    for x in child:
        assert trace(x@x@x) == trace(child[0]@child[0]@child[0])
        assert trace((x@x)@(x@x)) == trace((child[0]@child[0])@(child[0]@child[0]))
        assert trace(x@x@X3) == trace(child[0]@child[0]@X3)
    x = child[0]
    c3, c4, v23 = trace(x@x@x), trace((x@x)@(x@x)), trace(x@x@X3)
    total_u = sum(U)
    vectors = [X-mu*identity, X2-Q(1,2)*identity, X3-t3*identity,
               sum(Y)-m*mu*identity, total_u]
    expected = added_column(m, 2, mu, kappa, t3, c3, c4, v23)
    assert [trace(v@total_u) for v in vectors] == expected
    assert expected[-1] > 0
    return [str(v) for v in expected]


def audit(prior, values, grid=None):
    rows = []
    for a in range(2, 6):
        parent = a, 5, 6-a
        child = a-1, 5, 7-a
        mom = [prior.moment(values, parent, deg) for deg in range(7)]
        v13 = prior.moment(values, child, 1, 3)
        v23 = prior.moment(values, child, 2, 3)
        c3, c4 = [prior.moment(values, child, deg) for deg in (3, 4)]
        if grid is not None:
            marginals, cells = grid
            for deg, expected in [(3,c3), (4,c4)]:
                assert sum(w*x**deg for x,w in marginals[child]) == expected
            for deg, expected in [(1,v13), (2,v23)]:
                assert sum(w*x**deg*y**3 for x,y,w in cells[child]) == expected
            for deg, expected in enumerate(mom):
                assert sum(w*y**deg for y,w in marginals[parent]) == expected
        matrix = prior.gram(a, mom, v13)
        if a == 5:
            # The preceding audit summed over ten sites. Here retain one fixed side.
            z = a*(Q(1,27)-mom[1]**2)
            u = a*(v13/3-mom[1]*mom[3])
            g = z+a*(a-1)*(Q(1,243)-mom[1]**2)
            matrix[3] = [z, Q(), u, g]
            for i in range(3):
                matrix[i][3] = matrix[3][i]
        new = added_column(a, 3, mom[1], Q(1,27), mom[3], c3, c4, v23)
        for i, row in enumerate(matrix):
            row.append(new[i])
        matrix.append(new)
        negative = defaultdict(int)
        sample = {}
        checks = 0
        for size in range(1, 6):
            for index in combinations(range(5), size):
                checks += 1
                sub = [[matrix[i][j] for j in index] for i in index]
                det = prior.determinant(sub)
                if det < 0:
                    group = "contains_child_square" if 4 in index else "previous"
                    negative[group] += 1
                    if group not in sample:
                        sample[group] = [index, str(det)]
        rows.append(dict(cut=parent, checked=checks, negative=dict(negative), samples=sample))
    return rows


def main():
    root, out = map(Path, sys.argv[1:])
    exp = root.resolve()/"experiments"
    sys.path.insert(0, str(exp/"collective-erasure-moment-gram"))
    sys.path.insert(0, str(root.resolve()/"handovers/six-copy-contractions"))
    import check as prior

    src = exp/"nested-partial-transpose"
    matrix = json.loads((src/"fit.json").read_text())
    grid = json.loads(gzip.decompress((src/"coupling-flat-24.json.gz").read_bytes()))
    marginals, cells = defaultdict(list), defaultdict(list)
    for cut, x, mass in grid["marginals"]:
        marginals[tuple(cut)].append((Q(x), Q(mass)))
    for cut, arm, x, y, mass in grid["cells"]:
        if arm == 0:
            cells[tuple(cut)].append((Q(x), Q(y), Q(mass)))
    result = {
        "control_last_column": control(),
        "matrix": audit(prior, prior.keyed(matrix)),
        "grid": audit(prior, prior.keyed(grid), (marginals,cells)),
    }
    out.write_text(json.dumps(result, indent=2) + "\n")
    print({label: [(row["cut"], row["negative"]) for row in result[label]]
           for label in ("matrix", "grid")})


if __name__ == "__main__":
    main()
