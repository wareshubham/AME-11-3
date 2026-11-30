"""Check the parent commutator identities on exact balanced tripartite controls."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
import json
from pathlib import Path

from evaluator.exact import add, conj, mul


ZERO = (0, 0)
ONE = (1, 0)
OMEGA = (ONE, (0, 1), (-1, -1))


def scale(value, factor):
    return factor*value[0], factor*value[1]


def accumulate(matrix, key, value):
    answer = add(matrix.get(key, ZERO), value)
    if answer == ZERO:
        matrix.pop(key, None)
    else:
        matrix[key] = answer


def multiply(left, right):
    rows = defaultdict(list)
    for (middle, column), value in right.items():
        rows[middle].append((column, value))
    result = {}
    for (row, middle), value in left.items():
        for column, other in rows[middle]:
            accumulate(result, (row, column), mul(value, other))
    return result


def difference(left, right):
    result = left.copy()
    for key, value in right.items():
        accumulate(result, key, scale(value, -1))
    return result


def trace(matrix):
    result = ZERO
    for (row, column), value in matrix.items():
        if row == column:
            result = add(result, value)
    if result[1]:
        raise ValueError("Expected a rational trace")
    return result[0]


def reduced(amplitudes, sites, factor):
    outside = [i for i in range(3) if i not in sites]
    fibres = defaultdict(list)
    for point, amplitude in amplitudes.items():
        fibres[tuple(point[i] for i in outside)].append((tuple(point[i] for i in sites), amplitude))
    output = {}
    for fibre in fibres.values():
        for (row, v), (column, w) in product(fibre, repeat=2):
            accumulate(output, (row, column), scale(mul(v, conj(w)), factor))
    return output


def lift(pair, outer, dimension):
    result = {}
    for ((a, x), (b, y)), value in pair.items():
        for z in range(dimension):
            row, column = ((a, x, z), (b, y, z)) if outer == 1 else ((a, z, x), (b, z, y))
            result[row, column] = value
    return result


def average_outer(matrix, dimension):
    result = {}
    for (row, column), value in matrix.items():
        if row[1:] == column[1:]:
            accumulate(result, (row[0], column[0]), scale(value, F(1, dimension**2)))
    return result


def choi_gram(projector, dimension):
    blocks = defaultdict(dict)
    for ((a, x), (b, y)), value in projector.items():
        blocks[a, b][x, y] = value
    gram = {}
    for (u, block), (v, other) in product(blocks.items(), repeat=2):
        for key in block.keys() & other.keys():
            accumulate(gram, (u, v), scale(mul(conj(block[key]), other[key]), F(3, dimension)))
    return gram


def gram_contraction(matrix, factor):
    # In the normalized matrix-unit basis sqrt(3) E_ab, sum F_u F_v^*
    # and transpose to return an operator on the shared physical site.
    result = {}
    for ((a, b), (c, d)), value in matrix.items():
        if b == d:
            accumulate(result, (c, a), scale(value, 3*factor))
    return result


def check(amplitudes, dimension, expected_delta, expected_commutator):
    norm = sum(mul(value, conj(value))[0] for value in amplitudes.values())
    for site, size in enumerate((3, dimension, dimension)):
        expected = {((i,), (i,)): (F(1, size), 0) for i in range(size)}
        if reduced(amplitudes, (site,), F(1, norm)) != expected:
            raise ValueError("Control does not have all one-block marginals flat")
    left = reduced(amplitudes, (0, 1), F(dimension, norm))
    right = reduced(amplitudes, (0, 2), F(dimension, norm))
    gram = choi_gram(left, dimension)
    if gram != choi_gram(right, dimension) or trace(gram) != 3:
        raise ValueError("The normalized Choi Grams differ")
    squared = multiply(gram, gram)
    delta = 3 - trace(squared)
    if delta != expected_delta:
        raise ValueError("Incorrect control deficit")
    p, q = lift(left, 1, dimension), lift(right, 2, dimension)
    pq, qp = multiply(p, q), multiply(q, p)
    comm = difference(pq, qp)
    adjoint = {(column, row): conj(value) for (row, column), value in comm.items()}
    partial = average_outer(multiply(adjoint, comm), dimension)
    if partial != gram_contraction(difference(gram, squared), F(2, 27)):
        raise ValueError("The local commutator identity failed")
    if partial != {(i, i): (v, 0) for i, v in enumerate(expected_commutator) if v}:
        raise ValueError("Unexpected local commutator control")
    alternating = average_outer(multiply(pq, pq), dimension)
    if alternating != gram_contraction(squared, F(1, 27)):
        raise ValueError("The alternating overlap identity failed")
    return {"outer_dimension": dimension, "gram_square_trace": str(trace(squared)),
            "deficit": str(delta), "normalized_commutator_square": str(F(trace(partial), 3)),
            "normalized_alternating_overlap": str(F(trace(alternating), 3)),
            "shared_site_commutator_diagonal": [str(x) for x in expected_commutator]}


def controls():
    ghz = {(a, a, a): ONE for a in range(3)}
    wedge = {}
    for perm in permutations(range(3)):
        parity = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3)) % 2
        wedge[perm] = (1-2*parity, 0)
    weyl = {(a, x, (x + (a == 1)) % 3): OMEGA[x] if a == 2 else ONE
            for a, x in product(range(3), repeat=2)}
    rotated = ghz.copy()
    rotation = ((F(3, 5), F(-4, 5), 0), (F(4, 5), F(3, 5), 0), (0, 0, 1))
    rotated.update({(i, j+3, j+3): (rotation[i][j], 0)
                    for i, j in product(range(3), repeat=2) if rotation[i][j]})
    return {
        "ghz": check(ghz, 3, 0, (0, 0, 0)),
        "antisymmetric": check(wedge, 3, F(3, 2), (F(1, 9),)*3),
        "weyl_triple": check(weyl, 3, F(4, 3), (F(8, 81),)*3),
        "two_rotated_ghz_blocks": check(rotated, 6, F(288, 625), (F(32, 625), F(32, 625), 0)),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    document = json.dumps({"controls": controls(), "verified": True}, sort_keys=True) + "\n"
    args.output.write_text(document)
    print(document, end="")
