"""Audit the residual sixth-root phase orbits using exact binary equations."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from logical_prime_power_phases import DIRECTIONS, added, graph_rays, phase_masks, weyl_coefficients


VARIABLES = 26  # The sign at the origin is fixed by global phase.
RIGHT = 1 << VARIABLES
COEFFICIENTS = RIGHT - 1


def impose(system, equations):
    """Return a canonical binary affine system, or None for inconsistency."""
    rows = list(system)
    for value in equations:
        for i in range(VARIABLES - 1, -1, -1):
            if rows[i] and value & (1 << i):
                value ^= rows[i]
        bits = value & COEFFICIENTS
        if not bits:
            if value:
                return None
            continue
        pivot = bits.bit_length() - 1
        for i in range(pivot + 1, VARIABLES):
            if rows[i] & (1 << pivot):
                rows[i] ^= value
        rows[pivot] = value
    return tuple(rows)


def translated_bits(mask, translation):
    result = 0
    while mask:
        least = mask & -mask
        result |= 1 << translation[least.bit_length() - 1]
        mask -= least
    return result


def shift_tables():
    result = []
    for a in DIRECTIONS:
        inverse = [added(x, added(a, a)) for x in range(27)]
        result.append(tuple(tuple(translated_bits(i << (9*j), inverse) for i in range(512))
                            for j in range(3)))
    return tuple(result)


def instances(representative, graphs):
    masks = phase_masks(representative)
    equations = {}
    for ray, word in enumerate(masks):
        u, v = weyl_coefficients(word)
        if u % 2 or v % 2:
            continue
        a = DIRECTIONS[ray // 27]
        forward = [added(x, a) for x in range(27)]
        conditions = []
        for exponent, coefficient in zip(word[:2], (u, v), strict=True):
            positions = exponent | word[2]
            terms = (positions ^ translated_bits(positions, forward)) >> 1
            conditions.append(terms | (((coefficient // 2) % 2) << VARIABLES))
        equations[ray] = tuple(conditions)
    unique = sorted({tuple(r for r in graph if r in equations) for graph in graphs}, key=lambda g: (len(g), g))
    minimal = []
    for clause in unique:
        if not any(set(small) <= set(clause) for small in minimal):
            minimal.append(clause)
    if not minimal or not minimal[0]:
        raise ValueError("The supplied representative already has a mod-2 graph")
    return masks, equations, minimal


def assignments(system):
    particular = sum(1 << i for i, row in enumerate(system) if row & RIGHT)
    kernel = []
    for j, row in enumerate(system):
        if not row:
            bit = 1 << j
            kernel.append(bit | sum(1 << i for i, r in enumerate(system) if r & bit))
    value = particular
    for index in range(1 << len(kernel)):
        if index:
            value ^= kernel[(index & -index).bit_length() - 1]
        yield value << 1


def is_blocking(sign, masks, clauses, translations):
    cache = {}
    shifts = {}

    def vanishes(ray):
        if ray not in cache:
            direction = ray // 27
            if direction not in shifts:
                a, b, c = translations[direction]
                moved = a[sign & 511] | b[(sign >> 9) & 511] | c[sign >> 18]
                shifts[direction] = sign ^ moved
            negative = shifts[direction]
            signed = [word.bit_count() - 2 * (negative & word).bit_count() for word in masks[ray]]
            cache[ray] = signed[0] == signed[1] == signed[2]
        return cache[ray]

    return all(any(vanishes(ray) for ray in clause) for clause in clauses)


class BoundReached(Exception):
    pass


class BlockerFound(Exception):
    pass


def search(representative, graphs, translations, node_limit, sign_limit):
    masks, equations, clauses = instances(representative, graphs)
    counts = Counter(nodes=0, exact_sign_checks=0, leaves=0)
    max_free = 0

    def explore(system):
        nonlocal max_free
        counts["nodes"] += 1
        if counts["nodes"] > node_limit:
            raise BoundReached("node limit")
        extended = {}
        branch = None
        for clause_index, clause in enumerate(clauses):
            children = {}
            for ray in clause:
                if ray not in extended:
                    extended[ray] = impose(system, equations[ray])
                candidate = extended[ray]
                if candidate == system:
                    break  # The entire affine region meets this clause.
                if candidate is not None:
                    children.setdefault(candidate, ray)
            else:
                if not children:
                    return [clause_index, []]
                if branch is None or len(children) < len(branch[1]):
                    branch = (clause_index, children)
                if len(children) == 1:
                    break
        if branch is not None:
            clause_index, children = branch
            return [clause_index, [[ray, explore(child)] for child, ray in children.items()]]
        counts["leaves"] += 1
        free = sum(row == 0 for row in system)
        max_free = max(max_free, free)
        if counts["exact_sign_checks"] + (1 << free) > sign_limit:
            raise BoundReached("sign limit")
        for sign in assignments(system):
            counts["exact_sign_checks"] += 1
            if is_blocking(sign, masks, clauses, translations):
                raise BlockerFound(sign)
        return None  # Exact enumeration leaf.

    try:
        tree = explore((0,) * VARIABLES)
        return {"status": "excluded", "tree": tree, "clauses": len(clauses), "max_free": max_free, **counts}
    except BlockerFound as found:
        return {"status": "blocking_example", "sign_mask": found.args[0],
                "clauses": len(clauses), "max_free": max_free, **counts}
    except BoundReached as reason:
        return {"status": "bounded_inconclusive", "reason": str(reason),
                "clauses": len(clauses), "max_free": max_free, **counts}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modular_certificate", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--node-limit", type=int, default=25000)
    parser.add_argument("--sign-limit", type=int, default=262144)
    args = parser.parse_args()
    if min(args.node_limit, args.sign_limit) <= 0:
        parser.error("The two limits must be positive")
    modular = json.loads(args.modular_certificate.read_text())
    residual = [r for r in modular["records"] if r["graphs"]["2"] is None]
    if len(residual) != 119 or sum(r["orbit_size"] for r in residual) != 4974066:
        raise ValueError("Unexpected modulo-two exceptions")
    graphs = graph_rays()
    translations = shift_tables()
    results = Counter()
    counts = Counter()
    with args.output.open("w") as output:
        for record in residual:
            representative = record["representative"]
            result = search(representative, graphs, translations, args.node_limit, args.sign_limit)
            results[result["status"]] += 1
            for key in ("nodes", "exact_sign_checks", "leaves"):
                counts[key] += result[key]
            line = {"representative": representative, "orbit_size": record["orbit_size"], **result}
            print(json.dumps(line, separators=(",", ":"), sort_keys=True), file=output, flush=True)
            if result["status"] != "excluded":
                print(json.dumps({k: v for k, v in line.items() if k != "tree"}, sort_keys=True), flush=True)
        summary = {"status": "complete", "residual_orbits": len(residual), "outcomes": dict(results),
                   "totals": dict(counts), "source_sha256": sha256(args.modular_certificate.read_bytes()).hexdigest()}
        print(json.dumps(summary, sort_keys=True), file=output)
        print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
