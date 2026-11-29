"""Screen logical ternary phase orbits for Weyl graphs surviving reduction modulo p."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from verify_logical_ternary_phase_orbits import ANCHORS, POINTS, added, digits, encoded, frequency


PRIMES = (2, 5, 7)
FREE = tuple(i for i in range(27) if i not in ANCHORS)
DIRECTIONS = tuple(i for i, a in enumerate(POINTS) if i and next(x for x in a if x) == 1)


def phase_table(representative):
    values = [0] * 27
    for i, value in zip(FREE, digits(representative, 17), strict=True):
        values[i] = value
    return values


def graph_rays():
    results = []
    for graph in range(729):
        a, b, c, d, e, f = digits(graph, 6)
        matrix = ((a, b, c), (b, d, e), (c, e, f))
        results.append(tuple(27 * j + encoded(frequency(matrix, POINTS[direction]))
                             for j, direction in enumerate(DIRECTIONS)))
    return tuple(results)


def phase_masks(representative):
    values = phase_table(representative)
    masks = []
    characters = [[sum(x * y for x, y in zip(a, b, strict=True)) % 3 for a in POINTS] for b in POINTS]
    for direction in DIRECTIONS:
        derivative = [(values[x] - values[added(x, direction)]) % 3 for x in range(27)]
        for character in characters:
            word = [0] * 3
            for x, (phase, chi) in enumerate(zip(derivative, character, strict=True)):
                word[(phase + chi) % 3] |= 1 << x
            masks.append(tuple(word))
    return masks


def weyl_coefficients(word):
    zero, one, two = [mask.bit_count() for mask in word]
    return zero - two, one - two


def modular_scan(path):
    *orbits, source_summary = map(json.loads, path.read_text().splitlines())
    if source_summary != {"status": "complete", "classes": 3**17, "orbits": 833,
                          "blocking_orbits": 0, "worst_numerator_in_found_graphs": 9}:
        raise ValueError("The input is not the complete ternary phase certificate")
    graphs = graph_rays()
    successes = Counter()
    successful_classes = Counter()
    records = []
    for entry in orbits:
        representative = entry["representative"]
        coefficients = [weyl_coefficients(word) for word in phase_masks(representative)]
        if any(u % 3 or v % 3 for u, v in coefficients):
            raise ValueError("An unsigned numerator is not divisible by three")
        tests = {}
        for p in PRIMES:
            nonzero = [bool(u % p or v % p) for u, v in coefficients]
            witness = next((i for i, graph in enumerate(graphs) if all(nonzero[r] for r in graph)), None)
            if witness is not None:
                successes[p] += 1
                successful_classes[p] += entry["orbit_size"]
            tests[str(p)] = witness
        records.append({"representative": representative, "orbit_size": entry["orbit_size"], "graphs": tests})
    summary = {"orbits": len(orbits), "covered_classes": sum(r["orbit_size"] for r in records),
               "successes_by_prime": {str(p): successes[p] for p in PRIMES},
               "classes_by_prime": {str(p): successful_classes[p] for p in PRIMES},
               "source_sha256": sha256(path.read_bytes()).hexdigest()}
    if summary["covered_classes"] != 3**17 or summary["orbits"] != 833:
        raise ValueError("Unexpected input coverage")
    return {"status": "modular_complete", **summary, "records": records}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbit_certificate", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--verify", type=Path)
    args = parser.parse_args()
    result = modular_scan(args.orbit_certificate)
    if args.verify:
        if result != json.loads(args.verify.read_text()):
            raise ValueError("Modular certificates failed exact replay")
    else:
        args.output.write_text(json.dumps(result, separators=(",", ":"), sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "records"}, sort_keys=True))


if __name__ == "__main__":
    main()
