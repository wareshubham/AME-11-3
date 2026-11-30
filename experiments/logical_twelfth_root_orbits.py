"""Resolve the six truncated low-bit lists modulo affine symmetries."""

import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path

from logical_dyadic_second_bits import POINT_MASK, next_bit_inputs, search, translate
from logical_prime_power_phases import DIRECTIONS, POINTS, added, graph_rays, phase_table
from logical_sixth_root import COEFFICIENTS, instances, shift_tables, translated_bits
from verify_logical_ternary_phase_orbits import encoded


IDENTITY = tuple(range(27))
GROUP_ORDER = 303264
AFFINE_GENERATORS = [tuple(encoded(fn(x, y, z)) for x, y, z in POINTS) for fn in (
    lambda x, y, z: (y, z, x),
    lambda x, y, z: ((x + y) % 3, y, z),
    lambda x, y, z: (-x % 3, y, z),
    lambda x, y, z: ((x + 1) % 3, y, z),
)]


def compose(first, second):
    return tuple(first[x] for x in second)


def inverse(permutation):
    return tuple(permutation.index(x) for x in IDENTITY)


def normalize(phase):
    constant = phase[0]
    lx, ly, lz = [(phase[2*i] - phase[i]) % 3 for i in (1, 3, 9)]
    qx, qy, qz = [(phase[i] - constant - linear) % 3
                  for i, linear in zip((1, 3, 9), (lx, ly, lz), strict=True)]
    xy = phase[4] - constant - lx - ly - qx - qy
    xz = phase[10] - constant - lx - lz - qx - qz
    yz = phase[12] - constant - ly - lz - qy - qz
    return tuple((val - constant - lx*x - ly*y - lz*z - qx*x*x - qy*y*y - qz*z*z
                  - xy*x*y - xz*x*z - yz*y*z) % 3 for val, (x, y, z) in zip(phase, POINTS, strict=True))


def closure(generators):
    group = {IDENTITY}
    todo = [IDENTITY]
    for member in todo:
        for generator in generators:
            image = compose(member, generator)
            if image not in group:
                group.add(image)
                todo.append(image)
    return group


def stabilizer_generators(representative, orbit_size):
    initial = tuple(phase_table(representative))
    transport = {initial: IDENTITY}
    todo = [initial]
    generators = []
    group = {IDENTITY}
    for phase in todo:
        for generator in AFFINE_GENERATORS:
            moved_phase = normalize(compose(phase, generator))
            moved = compose(transport[phase], generator)
            if moved_phase in transport:
                stabilizer = compose(moved, inverse(transport[moved_phase]))
                if stabilizer not in group:
                    generators.append(stabilizer)
                    group = closure(generators)
            else:
                transport[moved_phase] = moved
                todo.append(moved_phase)
    if len(todo) != orbit_size or len(group) * orbit_size != GROUP_ORDER:
        raise ValueError("Schreier stabilizer failed the archived orbit size")
    return generators, len(group)


def exhaustive_masks(equations, clauses):
    """Intersect graph conditions on bitsets of the first 13 bits."""
    width = 13
    count = 1 << width
    field = count - 1
    full = (1 << count) - 1
    bit_patterns = []
    for i in range(width):
        stride = 1 << i
        repetition = full // ((1 << (2*stride)) - 1)
        bit_patterns.append(repetition * (((1 << stride) - 1) << stride))
    rays = {}
    for ray, (first, second) in equations.items():
        words = []
        for row in (first, second):
            parity = 0
            for i in range(width):
                if row & (1 << i):
                    parity ^= bit_patterns[i]
            words.append(parity)
        a, b = words
        buckets = ((full ^ a) & (full ^ b), a & (full ^ b), (full ^ a) & b, a & b)
        rays[ray] = ((first & COEFFICIENTS) >> width, (second & COEFFICIENTS) >> width, buckets)

    useful = [tuple(rays[r] for r in clause) for clause in clauses
              if all(any(row & COEFFICIENTS for row in equations[r]) for r in clause)]
    result = set()
    for high in range(count):
        feasible = full
        for clause in useful:
            covered = 0
            for u, v, buckets in clause:
                code = ((high & u).bit_count() & 1) | (((high & v).bit_count() & 1) << 1)
                covered |= buckets[code]
            feasible &= covered
            if not feasible:
                break
        while feasible:
            single = feasible & -feasible
            low = single.bit_length() - 1
            result.add(((high << width) | (low & field)) << 1)
            feasible ^= single
    return result


def candidate_masks(record, equations, clauses):
    count = record["first_order_candidates"]
    basis = record["span_basis"]
    if count == 1 << len(basis):
        masks = {0}
        for vector in basis:
            masks |= {mask ^ vector for mask in masks}
    else:
        masks = exhaustive_masks(equations, clauses)
    if len(masks) != count or not set(record["sample"]) <= masks:
        raise ValueError("Complete low-bit list contradicts the archived count or sample")
    return masks


def mask_orbits(candidates, generators):
    tables = []
    for generator in generators:
        inverted = inverse(generator)
        tables.append(tuple(tuple(translated_bits(i << (9*j), inverted) for i in range(512))
                            for j in range(3)))
    remaining = candidates - {0}
    for representative in sorted(remaining):
        if representative not in remaining:
            continue
        orbit = [representative]
        remaining.remove(representative)
        for mask in orbit:
            for table in tables:
                moved = translate(mask, table)
                if moved & 1:
                    moved ^= POINT_MASK
                if moved not in candidates:
                    raise ValueError("A generator does not preserve the first-order mask set")
                if moved in remaining:
                    remaining.remove(moved)
                    orbit.append(moved)
        yield representative, len(orbit)


def run(source, output, node_limit, sign_limit):
    raw = source.read_bytes()
    *records, _ = map(json.loads, raw.splitlines())
    work = sorted((r for r in records if r["first_order_candidates"] > 256),
                  key=lambda r: (r["first_order_candidates"], r["representative"]))
    if len(work) != 6:
        raise ValueError("Expected the six truncated archives")
    graphs = graph_rays()
    shifts = shift_tables()
    forward = tuple(tuple(added(x, a) for x in range(27)) for a in DIRECTIONS)
    totals = Counter()
    with gzip.open(output, "wt") as stream:
        def emit(record):
            print(json.dumps(record, sort_keys=True, separators=(",", ":")), file=stream, flush=True)

        for record in work:
            representative = record["representative"]
            phase, first, clauses = instances(representative, graphs)
            low_masks = candidate_masks(record, first, clauses)
            generators, order = stabilizer_generators(representative, record["orbit_size"])
            entries = list(mask_orbits(low_masks, generators))
            if sum(size for _, size in entries) != len(low_masks) - 1:
                raise ValueError("The exact search has incomplete symmetry coverage")
            emit({"kind": "orbit", "representative": representative, "orbit_size": record["orbit_size"],
                  "stabilizer_size": order, "generators": generators, "mask_orbits": len(entries),
                  "first_order_candidates": len(low_masks)})
            closed = True
            for low, size in entries:
                words, exact, _, clauses = next_bit_inputs(low, phase, first, graphs, shifts, forward)
                result = search("twelfth_root", clauses, exact, words, shifts, node_limit, sign_limit)
                closed &= result["status"] == "excluded"
                totals["mask_orbits"] += 1
                totals[result["status"]] += 1
                emit({"kind": "mask", "representative": representative, "low_mask": low,
                      "mask_orbit_size": size, **result})
            totals["excluded_ternary_orbits"] += closed
            totals["excluded_ternary_classes"] += record["orbit_size"] if closed else 0
            print(json.dumps({"representative": representative, "mask_orbits": len(entries), "excluded": closed}),
                  flush=True)
        summary = {"kind": "summary", "source_sha256": sha256(raw).hexdigest(), **totals}
        emit(summary)
        print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--node-limit", type=int, default=4096)
    parser.add_argument("--sign-limit", type=int, default=32768)
    args = parser.parse_args()
    if min(args.node_limit, args.sign_limit) <= 0:
        parser.error("The two limits must be positive")
    run(args.source, args.output, args.node_limit, args.sign_limit)
