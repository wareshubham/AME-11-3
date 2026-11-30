"""Certify exclusions from the next bit of anchored logical dyadic phases."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from logical_prime_power_phases import DIRECTIONS, added, graph_rays, weyl_coefficients
from logical_sixth_root import (COEFFICIENTS, RIGHT, VARIABLES, BlockerFound, BoundReached,
                                assignments, impose, instances, shift_tables, translated_bits)


MODES = ("twelfth_root", "higher_dyadic")
POINT_MASK = (1 << 27) - 1


def translate(mask, translation):
    low, middle, high = translation
    return low[mask & 511] | middle[(mask >> 9) & 511] | high[mask >> 18]


def next_bit_inputs(low, phase, first, graphs, shifts, forward):
    other = [translate(low, table) for table in shifts]
    words = {}
    exact = {}
    higher = {}
    for ray, equations in first.items():
        if any(((low >> 1) & row & COEFFICIENTS).bit_count() % 2 for row in equations):
            continue
        direction = ray // 27
        different = low ^ other[direction]
        borrow = different & other[direction]
        real = tuple(word & (POINT_MASK ^ different) for word in phase[ray])
        imaginary = tuple(word & different for word in phase[ray])
        words[ray] = (real, imaginary, borrow)
        exact_rows, higher_rows = [], []
        for group, base_negative in ((real, 0), (imaginary, borrow)):
            for exponent, base in zip(group[:2], weyl_coefficients(group), strict=True):
                positions = exponent | group[2]
                signed = base - 2 * ((exponent & base_negative).bit_count() -
                                     (group[2] & base_negative).bit_count())
                if signed % 2:
                    raise ValueError("A first-order survivor ray has an odd coordinate")
                mask = (positions ^ translated_bits(positions, forward[direction])) >> 1
                exact_rows.append(mask | ((signed // 2 % 2) * RIGHT))
                higher_rows.append(mask | (((borrow & positions).bit_count() % 2) * RIGHT))
        exact[ray] = exact_rows
        higher[ray] = higher_rows
    unique = sorted({tuple(ray for ray in graph if ray in words) for graph in graphs},
                    key=lambda clause: (len(clause), clause))
    minimal = []
    minimal_sets = []
    for clause in unique:
        support = set(clause)
        if not any(smaller <= support for smaller in minimal_sets):
            minimal.append(clause)
            minimal_sets.append(support)
    if not minimal or not minimal[0]:
        raise ValueError("The supplied low mask fails the first-order test")
    return words, exact, higher, minimal


def is_exact_blocker(high, words, clauses, shifts):
    differences = [high ^ translate(high, table) for table in shifts]
    zeros = {}

    def vanishes(ray):
        if ray not in zeros:
            real, imaginary, borrow = words[ray]
            changed = differences[ray // 27]
            zeros[ray] = True
            for group, negative in ((real, changed), (imaginary, changed ^ borrow)):
                counts = [word.bit_count() - 2 * (word & negative).bit_count() for word in group]
                if counts[0] != counts[1] or counts[0] != counts[2]:
                    zeros[ray] = False
                    break
        return zeros[ray]

    return all(any(vanishes(ray) for ray in clause) for clause in clauses)


def search(mode, clauses, equations, words, shifts, node_limit, sign_limit):
    counts = Counter(nodes=0, exact_sign_checks=0)

    def explore(system):
        counts["nodes"] += 1
        if counts["nodes"] > node_limit:
            raise BoundReached("node limit")
        extended = {}
        branch = None
        for index, clause in enumerate(clauses):
            children = {}
            for ray in clause:
                if ray not in extended:
                    extended[ray] = impose(system, equations[ray])
                child = extended[ray]
                if child == system:
                    break
                if child is not None:
                    children.setdefault(child, ray)
            else:
                if not children:
                    return [index, []]
                if branch is None or len(children) < len(branch[1]):
                    branch = (index, children)
                if len(children) == 1:
                    break
        if branch is not None:
            index, children = branch
            return [index, [[ray, explore(child)] for child, ray in children.items()]]
        if mode == "higher_dyadic":
            raise BlockerFound(next(assignments(system)))
        free = system.count(0)
        if counts["exact_sign_checks"] + (1 << free) > sign_limit:
            raise BoundReached("sign limit")
        for high in assignments(system):
            counts["exact_sign_checks"] += 1
            if is_exact_blocker(high, words, clauses, shifts):
                raise BlockerFound(high)
        return None

    try:
        tree = explore((0,) * VARIABLES)
        return {"status": "excluded", "tree": tree, **counts}
    except BlockerFound as found:
        status = "exact_blocker" if mode == "twelfth_root" else "congruence_survivor"
        return {"status": status, "high_mask": found.args[0], **counts}
    except BoundReached as reason:
        return {"status": "bounded_inconclusive", "reason": str(reason), **counts}


def run(source, output, node_limit, sign_limit):
    raw = source.read_bytes()
    *records, _ = map(json.loads, raw.splitlines())
    work = [r for r in records if 1 < r["first_order_candidates"] <= 256]
    graphs = graph_rays()
    shifts = shift_tables()
    forward = tuple(tuple(added(x, a) for x in range(27)) for a in DIRECTIONS)
    totals = {mode: Counter() for mode in MODES}
    closed = Counter()
    tested = 0
    with output.open("w") as stream:
        for record in work:
            representative = record["representative"]
            size = record["orbit_size"]
            masks = record["sample"]
            if not masks or masks[0] or len(set(masks)) != record["first_order_candidates"]:
                raise ValueError("Expected a complete anchored low-mask list")
            phase, first, _ = instances(representative, graphs)
            orbit = {mode: True for mode in MODES}
            for low in masks[1:]:
                words, exact, higher, clauses = next_bit_inputs(low, phase, first, graphs, shifts, forward)
                results = {}
                for mode, equations in zip(MODES, (exact, higher), strict=True):
                    result = search(mode, clauses, equations, words, shifts, node_limit, sign_limit)
                    totals[mode][result["status"]] += 1
                    orbit[mode] &= result["status"] == "excluded"
                    results[mode] = result
                tested += 1
                print(json.dumps({"representative": representative, "low_mask": low, **results},
                                 separators=(",", ":"), sort_keys=True), file=stream, flush=True)
            if orbit["twelfth_root"]:
                closed["twelfth_root_orbits"] += 1
                closed["twelfth_root_classes"] += size
            if all(orbit.values()):
                closed["arbitrary_dyadic_orbits"] += 1
                closed["arbitrary_dyadic_classes"] += size
        summary = {"status": "complete", "source_sha256": sha256(raw).hexdigest(),
                   "orbits_tested": len(work), "low_masks_tested": tested,
                   "outcomes": {mode: dict(counts) for mode, counts in totals.items()}, **closed}
        print(json.dumps(summary, sort_keys=True), file=stream)
        print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--node-limit", type=int, default=1024)
    parser.add_argument("--sign-limit", type=int, default=4096)
    args = parser.parse_args()
    if min(args.node_limit, args.sign_limit) <= 0:
        parser.error("The two limits must be positive")
    run(args.source, args.output, args.node_limit, args.sign_limit)
