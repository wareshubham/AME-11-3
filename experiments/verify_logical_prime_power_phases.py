"""Replay modular Weyl certificates by splitting into translation lines."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


POINTS = tuple(product(range(3), repeat=3))
ANCHORS = {0, 1, 2, 3, 6, 9, 18, 4, 10, 12}
PRIMES = (2, 5, 7)


def index(point):
    a, b, c = point
    return a + 3*b + 9*c


def shift(x, y):
    return tuple((a+b) % 3 for a, b in zip(x, y, strict=True))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True)) % 3


def ternary(number, length):
    result = []
    for _ in range(length):
        number, digit = divmod(number, 3)
        result.append(digit)
    if number:
        raise ValueError("Out-of-range ternary code")
    return result


def lines(a):
    seen = set()
    result = []
    for x in POINTS:
        if x not in seen:
            y = shift(x, a)
            z = shift(y, a)
            seen.update((x, y, z))
            result.append((x, y, z))
    if len(result) != 9:
        raise ValueError("Wrong number of translation lines")
    return result


def matrix_graph(code, directions):
    a, b, c, d, e, f = ternary(code, 6)
    matrix = ((a,b,c), (b,d,e), (c,e,f))
    return tuple(tuple(dot(a, row) for row in matrix) for a in directions)


def verify(source, artifact):
    original = source.read_bytes()
    *archive, summary = map(json.loads, original.splitlines())
    report = json.loads(artifact.read_text())
    if (summary["classes"] != 3**17 or summary["orbits"] != 833
            or report["source_sha256"] != sha256(original).hexdigest()):
        raise ValueError("The archived coverage or hash does not match")
    directions = [a for a in POINTS if any(a) and next(x for x in a if x) == 1]
    partitions = [lines(a) for a in directions]
    graphs = [matrix_graph(i, directions) for i in range(729)]
    tally, sizes = Counter(), Counter()
    exception_checks = 0
    for src, record in zip(archive, report["records"], strict=True):
        rep = record["representative"]
        if (rep, record["orbit_size"]) != (src["representative"], src["orbit_size"]):
            raise ValueError("The modular report did not preserve an orbit")
        values = dict.fromkeys(POINTS, 0)
        free = sorted((x for x in POINTS if index(x) not in ANCHORS), key=index)
        values.update(zip(free, ternary(rep, 17), strict=True))
        coefficients = []
        for partition in partitions:
            derivative = [
                (x, y, z, (values[x]-values[y]) % 3, (values[y]-values[z]) % 3)
                for x, y, z in partition
            ]
            row = {}
            for b in POINTS:
                counts = [0, 0, 0]
                for x, y, _, dx, dy in derivative:
                    first, second = (dx+dot(b,x)) % 3, (dy+dot(b,y)) % 3
                    # The exponents on a line sum to zero modulo three.
                    if first == second:
                        counts[first] += 3
                row[b] = (counts[0]-counts[2], counts[1]-counts[2])
            coefficients.append(row)
        for p in PRIMES:
            def good(graph):
                return all(any(v % p for v in row[b])
                           for row, b in zip(coefficients, graph, strict=True))
            chosen = record["graphs"][str(p)]
            if chosen is None:
                if any(map(good, graphs)):
                    raise ValueError("A reported exception has a surviving graph")
                exception_checks += 1
            else:
                if type(chosen) is not int or not 0 <= chosen < len(graphs) or not good(graphs[chosen]):
                    raise ValueError("A modular graph witness failed")
                tally[str(p)] += 1
                sizes[str(p)] += record["orbit_size"]
    if dict(tally) != report["successes_by_prime"] or dict(sizes) != report["classes_by_prime"]:
        raise ValueError("Aggregate coverage did not replay")
    return {"verified": True, "successful_orbits": dict(tally), "successful_phase_classes": dict(sizes),
            "exception_orbit_prime_pairs_checked": exception_checks}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbit_certificate", type=Path)
    parser.add_argument("modular_certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.orbit_certificate, args.modular_certificate), sort_keys=True))
