"""Check affine mask coverage and each twelfth-root certificate independently."""

import argparse
from collections import Counter, deque
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from verify_logical_dyadic_low_bits import all_clauses
from verify_logical_dyadic_second_bits import anchored_mask, blocks, check_tree, conditions, raw_terms
from verify_logical_sixth_root import ORDERED_POINTS, VARIABLES, independent_geometry, phase_data
from verify_logical_prime_power_phases import ANCHORS, index, ternary
from verify_logical_ternary_phase_orbits import rank_mod3


def verify_generator(permutation, phases):
    if sorted(permutation) != list(range(27)):
        raise ValueError("A recorded generator is not a permutation")
    translation = ORDERED_POINTS[permutation[0]]
    columns = [tuple((v - t) % 3 for v, t in zip(ORDERED_POINTS[permutation[i]], translation, strict=True))
               for i in (1, 3, 9)]
    rows = []
    for i, (x, y, z) in enumerate(ORDERED_POINTS):
        image = tuple((t + x*a + y*b + z*c) % 3 for t, (a, b, c) in zip(translation, zip(*columns), strict=True))
        if permutation[i] != index(image):
            raise ValueError("A recorded permutation is not affine")
        difference = phases[permutation[i]] - phases[i]
        rows.append([1, x, y, z, x*x, y*y, z*z, x*y, x*z, y*z, difference % 3])
    if rank_mod3(rows) != 10:
        raise ValueError("The affine generator changes the quadratic phase quotient")


def generated_group(generators):
    identity = tuple(range(27))
    pending = deque([identity])
    visited = {identity}
    while pending:
        element = pending.popleft()
        for generator in generators:
            new = tuple(generator[x] for x in element)
            if new not in visited:
                visited.add(new)
                pending.append(new)
    return visited


def images(mask, group):
    result = set()
    for perm in group:
        parity = (mask >> perm[0]) & 1
        image = sum(1 << i for i, x in enumerate(perm) if ((mask >> x) & 1) != parity)
        result.add(image)
    return result


def start_orbit(entry, archived, graphs):
    representative = entry["representative"]
    phases = [0] * 27
    for x, v in zip((i for i in range(27) if i not in ANCHORS), ternary(representative, 17), strict=True):
        phases[x] = v
    generators = [tuple(p) for p in entry["generators"]]
    for generator in generators:
        verify_generator(generator, phases)
    group = generated_group(generators)
    if (len(group) != entry["stabilizer_size"] or len(group) * archived["orbit_size"] != 303264
            or entry["orbit_size"] != archived["orbit_size"]
            or entry["first_order_candidates"] != archived["first_order_candidates"]):
        raise ValueError("Stabilizer or archived low-mask size disagrees")
    eqs, _, clauses = phase_data(representative, graphs)
    return group, eqs, clauses


def verify(source, certificate):
    raw = source.read_bytes()
    *records, _ = map(json.loads, raw.splitlines())
    required = {r["representative"]: r for r in records if r["first_order_candidates"] > 256}
    graphs = independent_geometry()
    totals = Counter()
    effort = Counter()
    unresolved = []
    with gzip.open(certificate, "rt") as stream:
        rows = iter(map(json.loads, stream))
        for entry in rows:
            if entry["kind"] == "summary":
                summary = entry
                break
            if entry["kind"] != "orbit":
                raise ValueError("Expected a ternary orbit header")
            representative = entry["representative"]
            archived = required.pop(representative)
            group, low_equations, low_clauses = start_orbit(entry, archived, graphs)
            terms = raw_terms(representative)
            covered = {0}
            closed = True
            for _ in range(entry["mask_orbits"]):
                record = next(rows)
                low = record["low_mask"]
                if (record["kind"] != "mask" or record["representative"] != representative
                        or not anchored_mask(low) or low == 0
                        or not all_clauses(low, low_equations, low_clauses)):
                    raise ValueError("Invalid first-order orbit representative")
                orbit = images(low, group)
                if min(orbit) != low or len(orbit) != record["mask_orbit_size"] or not covered.isdisjoint(orbit):
                    raise ValueError("Incorrect or duplicate affine low-mask orbit")
                covered.update(orbit)

                status = record["status"]
                if status == "excluded":
                    exact, _, clauses = conditions(terms, low, graphs)
                    effort_before = effort.copy()
                    check_tree(record["tree"], (0,) * VARIABLES, exact, clauses, terms, low, False, effort)
                    if any(record[key] != effort[key] - effort_before[key] for key in ("nodes", "exact_sign_checks")):
                        raise ValueError("Tree effort differs on replay")
                elif status == "exact_blocker":
                    high = record["high_mask"]
                    if not anchored_mask(high) or not blocks(terms, low, high, graphs):
                        raise ValueError("A reported blocker is not exact")
                elif status != "bounded_inconclusive":
                    raise ValueError("Unknown search status")
                if status != "excluded":
                    closed = False
                    unresolved.append({key: record[key] for key in ("representative", "low_mask", "status")})
                totals[status] += 1
                totals["mask_orbits"] += 1
            if len(covered) != archived["first_order_candidates"] or not set(archived["sample"]) <= covered:
                raise ValueError("The generated low-mask orbits do not cover the archived set")
            totals["excluded_ternary_orbits"] += closed
            totals["excluded_ternary_classes"] += archived["orbit_size"] if closed else 0
        else:
            raise ValueError("Missing final summary")
        if next(rows, None) is not None:
            raise ValueError("Unexpected records after the summary")
    if required or summary != {"kind": "summary", "source_sha256": sha256(raw).hexdigest(), **totals}:
        raise ValueError("Incomplete coverage or inconsistent summary")
    return {"verified": True, "independent_group_and_arithmetic": True, "unresolved": unresolved,
            "proof_effort": dict(effort), **summary}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.source, args.certificate), sort_keys=True))
