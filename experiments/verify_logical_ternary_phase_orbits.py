"""Verify the Weyl certificates and an independent affine Burnside count."""

import argparse
from itertools import product
import json
from pathlib import Path


POINTS = [(i % 3, i // 3 % 3, i // 9) for i in range(27)]
ANCHORS = {0, 1, 2, 3, 6, 9, 18, 4, 10, 12}


def encoded(point):
    x, y, z = point
    return x + 3 * y + 9 * z


def digits(code, length):
    for _ in range(length):
        yield code % 3
        code //= 3


def added(left, right):
    return encoded(tuple((x + y) % 3 for x, y in zip(POINTS[left], POINTS[right], strict=True)))


def frequency(matrix, direction):
    return tuple(sum(a * b for a, b in zip(row, direction, strict=True)) % 3 for row in matrix)


def direct_weyl_check(representative, graph):
    f = [0] * 27
    free = [x for x in range(27) if x not in ANCHORS]
    for x, value in zip(free, digits(representative, 17), strict=True):
        f[x] = value
    a, b, c, d, e, g = digits(graph, 6)
    matrix = ((a, b, c), (b, d, e), (c, e, g))
    smallest = 729
    for i, translation in enumerate(POINTS[1:], start=1):
        if next(x for x in translation if x) != 1:
            continue
        z = frequency(matrix, translation)
        bins = [0, 0, 0]
        for x, point in enumerate(POINTS):
            phase = f[x] - f[added(x, i)] + sum(a * b for a, b in zip(point, z, strict=True))
            bins[phase % 3] += 1
        real, omega = bins[0] - bins[2], bins[1] - bins[2]
        smallest = min(smallest, real**2 - real * omega + omega**2)
    return smallest


def affine_linear_maps():
    """Enumerate independent columns in F_3^3."""
    result = []
    for i, j, k in product(range(1, 27), repeat=3):
        a, b, c = POINTS[i], POINTS[j], POINTS[k]
        determinant = (a[0] * (b[1]*c[2] - b[2]*c[1])
                       + a[1] * (b[2]*c[0] - b[0]*c[2])
                       + a[2] * (b[0]*c[1] - b[1]*c[0]))
        if determinant % 3:
            mapping = tuple(encoded(tuple((x*p + y*q + z*r) % 3
                                         for p, q, r in zip(a, b, c, strict=True)))
                            for x, y, z in POINTS)
            result.append(mapping)
    return result


def conjugacy_classes():
    """Partition all affine actions using conjugation by four generators."""
    linear = affine_linear_maps()
    lookup = {p: i for i, p in enumerate(linear)}
    if len(lookup) != 11232:
        raise ValueError("Wrong size for GL(3,3)")
    generators = [tuple(encoded(f(*p)) for p in POINTS) for f in (
        lambda x, y, z: (y, z, x),
        lambda x, y, z: ((x+y) % 3, y, z),
        lambda x, y, z: (-x % 3, y, z),
    )]
    conjugated = []
    for g in generators:
        inverse = [g.index(x) for x in range(27)]
        conjugated.append([lookup[tuple(g[mat[x]] for x in inverse)] for mat in linear])
    offset = [added(1, encoded(tuple(-x % 3 for x in POINTS[mat[1]]))) for mat in linear]
    additions = [[added(x, y) for y in range(27)] for x in range(27)]
    seen = bytearray(27 * len(linear))
    orbits = []
    for i, visited in enumerate(seen):
        if visited:
            continue
        queue = [i]
        seen[i] = 1
        for entry in queue:
            matrix, translation = divmod(entry, 27)
            for conjugate, g in zip(conjugated, generators, strict=True):
                out = 27 * conjugate[matrix] + g[translation]
                if not seen[out]:
                    queue.append(out)
                    seen[out] = 1
            out = 27 * matrix + additions[translation][offset[matrix]]
            if not seen[out]:
                queue.append(out)
                seen[out] = 1
        index, translation = divmod(i, 27)
        representative = tuple(additions[x][translation] for x in linear[index])
        orbits.append((representative, len(queue)))
    return orbits


def rank_mod3(matrix):
    rows = [row[:] for row in matrix]
    rank = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[pivot], rows[rank] = rows[rank], rows[pivot]
        base = [(x * rows[rank][j]) % 3 for x in rows[rank]]
        for i in range(rank + 1, len(rows)):
            factor = rows[i][j]
            if factor:
                rows[i] = [(x - factor*y) % 3 for x, y in zip(rows[i], base, strict=True)]
        rank += 1
        if rank == len(rows):
            break
    return rank


def burnside():
    quadratics = [[v % 3 for v in (1, x, y, z, x*x, y*y, z*z, x*y, x*z, y*z)] for x, y, z in POINTS]
    contribution = 0
    classes = conjugacy_classes()
    group_order = sum(size for _, size in classes)
    if group_order != 303264 or rank_mod3(quadratics) != 10:
        raise ValueError("Unexpected affine order or quadratic dimension")
    for permutation, size in classes:
        # Columns are (g-I) applied to point masses, together with the ten quadratics.
        matrix = [[(int(j == permutation[i]) - int(j == i)) % 3 for j in range(27)] + quadratics[i]
                  for i in range(27)]
        quotient_fixed_dimension = 27 - rank_mod3(matrix)
        contribution += size * 3**quotient_fixed_dimension
    count, remainder = divmod(contribution, group_order)
    if remainder:
        raise ValueError("Burnside average is not integral")
    return count, len(classes), group_order


def verify(path):
    *certificates, summary = map(json.loads, path.read_text().splitlines())
    if summary["status"] != "complete" or summary["blocking_orbits"] != 0:
        raise ValueError("The artifact does not certify the complete family")
    order = 303264
    covered = 0
    previous = -1
    smallest = 729
    for entry in certificates:
        representative, graph = entry["representative"], entry["matrix_code"]
        if not previous < representative < 3**17 or not 0 <= graph < 3**6:
            raise ValueError("Invalid representative or graph index")
        previous = representative
        size = entry["orbit_size"]
        if not 0 < size <= order or order % size:
            raise ValueError("Invalid affine orbit size")
        covered += size
        actual = direct_weyl_check(representative, graph)
        if actual < 9 or actual != entry["min_squared_numerator"]:
            raise ValueError(f"Incorrect Weyl bound for representative {representative}")
        smallest = min(smallest, actual)
    independent, conjugacy_count, independent_order = burnside()
    if (independent_order != order or independent != len(certificates) or independent != summary["orbits"]
            or covered != 3**17 or summary["classes"] != covered
            or smallest != summary["worst_numerator_in_found_graphs"]):
        raise ValueError("Coverage or aggregate bounds failed")
    return {"verified": True, "affine_group_order": order, "affine_conjugacy_classes": conjugacy_count,
            "burnside_orbits": independent, "graphs_replayed": len(certificates), "classes": covered,
            "minimum_squared_numerator": smallest}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    print(json.dumps(verify(parser.parse_args().artifact), sort_keys=True))
