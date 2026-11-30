"""Verify the final sign case by signed-coordinate sweep and independent convolution."""

import argparse
from collections import Counter
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryFile

from verify_logical_dyadic_second_bits import anchored_mask, blocks, numerator, raw_terms
from verify_logical_prime_power_phases import index, shift, ternary
from verify_logical_sixth_root import DIRECTIONS, ORDERED_POINTS, independent_geometry


def signed_coordinates(terms, low):
    return [tuple(numerator((term,), low, 0)) for term in terms]


def derivative_count(terms, coefficients):
    successor = {x: y for x, y, _ in terms}
    todo = set(successor)
    counts = Counter({(0, 0, 0, 0): 1})
    while todo:
        x = min(todo)
        y = successor[x]
        z = successor[y]
        if successor[z] != x:
            raise ValueError("Not a three-point translation line")
        todo.difference_update((x, y, z))
        # The three binary differences of any line have even parity.
        distribution = Counter()
        for p, q in product((1, -1), repeat=2):
            word = tuple(p*a + q*b + p*q*c for a, b, c in
                         zip(coefficients[x], coefficients[y], coefficients[z], strict=True))
            distribution[word] += 1
        combined = Counter()
        for left, m in counts.items():
            for right, n in distribution.items():
                combined[tuple(a + b for a, b in zip(left, right, strict=True))] += m*n
        counts = combined
    if sum(counts.values()) != 4**9:
        raise ValueError("Invalid line convolution coverage")
    return counts[(0, 0, 0, 0)]


def encode(stream, all_coefficients, graphs, mandatory):
    for a in DIRECTIONS:
        print(*(index(shift(x, a)) for x in ORDERED_POINTS), file=stream)
    for coefficients in all_coefficients:
        positions = []
        for axis in range(4):
            positions.extend(sum(1 << i for i, vector in enumerate(coefficients) if vector[axis] == sign)
                             for sign in (1, -1))
        print(*positions, file=stream)
    for graph in graphs:
        print(*graph, file=stream)
    print(mandatory, file=stream)


def verify(archive, result, binary):
    report = json.loads(result.read_text())
    representative, low = report["representative"], report["low_mask"]
    with gzip.open(archive, "rt") as stream:
        pending = {(r["representative"], r["low_mask"]): r["mask_orbit_size"]
                   for r in map(json.loads, stream) if r.get("status") == "bounded_inconclusive"}
    conjugate = sum((-digit % 3) * 3**i for i, digit in enumerate(ternary(representative, 17)))
    if (representative == conjugate or pending != {(representative, low): 1, (conjugate, low): 1}
            or sha256(archive.read_bytes()).hexdigest() != report["prior_certificate_sha256"]):
        raise ValueError("The input scope does not match the archived conjugate pair")
    terms = raw_terms(representative)
    graphs = independent_geometry()
    coefficients = [signed_coordinates(ray, low) for ray in terms]
    possible = [all(sum(axis) % 2 == 0 for axis in zip(*row, strict=True)) for row in coefficients]
    eligible = [tuple(r for r in graph if possible[r]) for graph in graphs]
    mandatory = min(range(len(graphs)), key=lambda g: len(eligible[g]))
    if mandatory != report["mandatory_graph"] or tuple(r["ray"] for r in report["rays"]) != eligible[mandatory]:
        raise ValueError("Mandatory graph or its parity-eligible rays disagree")
    expected_hits = []
    for record in report["rays"]:
        r = record["ray"]
        count = derivative_count(terms[r], coefficients[r])
        if record["zero_derivatives"] != count or record["anchored_sign_visits"] != count * 2**8:
            raise ValueError("Line derivative count failed independent convolution")
        if record["blocker_visits"]:
            sign = record["example"]
            if not anchored_mask(sign) or any(numerator(terms[r], low, sign)) or not blocks(terms, low, sign, graphs):
                raise ValueError("A reported exact blocker does not check")
        expected_hits.append(count * 2**8)
    with TemporaryFile(mode="w+t") as stream:
        encode(stream, coefficients, graphs, mandatory)
        stream.seek(0)
        result = subprocess.run([str(binary.resolve())], stdin=stream, capture_output=True, text=True, check=True)
    independent = json.loads(result.stdout)
    if independent["assignments"] != 2**26 or independent["ray_hits"] != expected_hits:
        raise ValueError("The independent sign sweep differs")
    if sum(count for _, count in independent["rejecting_graphs"]) + independent["blockers"] != independent["mandatory_signs"]:
        raise ValueError("The sweep did not classify every mandatory sign assignment")
    excluded = not any(r["blocker_visits"] for r in report["rays"])
    if excluded != (independent["blockers"] == 0) or report["status"] != ("excluded" if excluded else "exact_blocker"):
        raise ValueError("The two methods disagree about exact blockers")
    return {"verified": True, "conjugate_representative": conjugate, "mandatory_graph": mandatory, **independent}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.archive, args.certificate, args.binary), sort_keys=True))
