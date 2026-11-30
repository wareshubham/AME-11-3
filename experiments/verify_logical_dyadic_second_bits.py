"""Check next-bit certificates by independent Weyl evaluation and low-pivot elimination."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from verify_logical_prime_power_phases import ANCHORS, index, shift, ternary
from verify_logical_sixth_root import (DIRECTIONS, ORDERED_POINTS, RIGHT, ROOTS, VARIABLES,
                                       independent_geometry, leaf_assignments, restrict)


MODES = ("twelfth_root", "higher_dyadic")


def raw_terms(representative):
    phase = dict.fromkeys(ORDERED_POINTS, 0)
    phase.update(zip((x for x in ORDERED_POINTS if index(x) not in ANCHORS),
                     ternary(representative, 17), strict=True))
    return [
        tuple((index(x), index(y), ROOTS[(phase[x] - phase[y] + sum(u*v for u, v in zip(x, b))) % 3])
              for x in ORDERED_POINTS for y in (shift(x, a),))
        for a in DIRECTIONS for b in ORDERED_POINTS
    ]


def numerator(terms, low, high, modular=False):
    # At exponent d, the truncated powers in characteristic two have coefficients
    # indexed by submasks of d. In characteristic zero i^d selects one signed pair.
    result = [0] * (8 if modular else 4)
    for x, y, root in terms:
        hx = ((low >> x) & 1) + 2*((high >> x) & 1)
        hy = ((low >> y) & 1) + 2*((high >> y) & 1)
        exponent = (hx - hy) % 4
        if modular:
            for degree in range(4):
                if exponent & degree == degree:
                    result[2*degree] ^= root[0] & 1
                    result[2*degree + 1] ^= root[1] & 1
        else:
            start = 2 * (exponent % 2)
            factor = -1 if exponent >= 2 else 1
            result[start] += factor * root[0]
            result[start + 1] += factor * root[1]
    return result


def conditions(terms_by_ray, low, graphs):
    exact, higher = {}, {}
    for ray, terms in enumerate(terms_by_ray):
        baseline = numerator(terms, low, 0)
        # A ray survives the constant and linear tests iff both signed pairs are even.
        if any(value % 2 for value in baseline):
            continue
        modular_base = numerator(terms, low, 0, modular=True)
        exact_rows = [(value // 2 % 2)*RIGHT for value in baseline]
        higher_rows = [value*RIGHT for value in modular_base[4:]]
        incoming = {term[1]: term for term in terms}
        for bit in range(1, 27):
            incident = (terms[bit], incoming[bit])
            signed_base = numerator(incident, low, 0)
            signed_flip = numerator(incident, low, 1 << bit)
            eps_base = numerator(incident, low, 0, modular=True)
            eps_flip = numerator(incident, low, 1 << bit, modular=True)
            for j, value in enumerate(signed_flip):
                exact_rows[j] |= ((value - signed_base[j]) // 2 % 2) << (bit - 1)
                higher_rows[j] |= (eps_flip[4 + j] ^ eps_base[4 + j]) << (bit - 1)
        exact[ray], higher[ray] = exact_rows, higher_rows
    unique = {tuple(r for r in graph if r in exact) for graph in graphs}
    supports = {clause: set(clause) for clause in unique}
    clauses = sorted((clause for clause, rays in supports.items()
                      if not any(other < rays for other in supports.values())),
                     key=lambda clause: (len(clause), clause))
    if not clauses or not clauses[0]:
        raise ValueError("Expected an anchored low mask satisfying the first-order cover")
    return exact, higher, clauses


def anchored_mask(value):
    return type(value) is int and 0 <= value < (1 << 27) and value % 2 == 0


def blocks(terms, low, high, graphs, modular=False):
    zeros = {}

    def vanishes(ray):
        if ray not in zeros:
            zeros[ray] = not any(numerator(terms[ray], low, high, modular))
        return zeros[ray]

    return all(any(vanishes(ray) for ray in graph) for graph in graphs)


def check_tree(tree, rows, equations, clauses, terms, low, modular, count):
    count["nodes"] += 1
    if tree is None:
        if modular:
            raise ValueError("A congruence exclusion cannot have an exact enumeration leaf")
        for high in leaf_assignments(rows):
            count["exact_sign_checks"] += 1
            if blocks(terms, low, high, clauses):
                raise ValueError("An enumeration leaf contains an exact blocker")
        return
    index_, children = tree
    if type(index_) is not int or not 0 <= index_ < len(clauses):
        raise ValueError("Invalid clause index")
    by_ray = {r: restrict(rows, equations[r]) for r in clauses[index_]}
    expected = set(by_ray.values()) - {None}
    visited = set()
    for ray, child in children:
        subspace = by_ray.get(ray)
        if subspace is None or subspace == rows or subspace in visited:
            raise ValueError("Non-strict, invalid, or duplicate affine child")
        check_tree(child, subspace, equations, clauses, terms, low, modular, count)
        visited.add(subspace)
    if expected != visited:
        raise ValueError("The proof tree omits a possible zero-ray condition")


def verify(source, result):
    raw = source.read_bytes()
    *previous, _ = map(json.loads, raw.splitlines())
    planned = [r for r in previous if 1 < r["first_order_candidates"] <= 256]
    expected = {(r["representative"], low) for r in planned for low in r["sample"][1:]}
    *records, summary = map(json.loads, result.read_text().splitlines())
    if len(records) != len(expected):
        raise ValueError("Wrong number of mask records")
    for record in planned:
        low_masks = record["sample"]
        if (len(set(low_masks)) != record["first_order_candidates"] or low_masks[0] != 0
                or not all(anchored_mask(low) for low in low_masks)):
            raise ValueError("The prior certificate does not give a complete anchored list")
    graphs = independent_geometry()
    all_terms = {r["representative"]: raw_terms(r["representative"]) for r in planned}
    failed = {mode: set() for mode in MODES}
    outcomes = {mode: Counter() for mode in MODES}
    effort = {mode: Counter() for mode in MODES}
    for record in records:
        representative, low = record["representative"], record["low_mask"]
        expected.remove((representative, low))
        terms = all_terms[representative]
        exact, higher, clauses = conditions(terms, low, graphs)
        for mode, equations in zip(MODES, (exact, higher), strict=True):
            entry = record[mode]
            status = entry["status"]
            modular = mode == "higher_dyadic"
            count = Counter(nodes=0, exact_sign_checks=0)
            if status == "excluded":
                check_tree(entry["tree"], (0,) * VARIABLES, equations, clauses, terms, low, modular, count)
                if any(entry[key] != value for key, value in count.items()):
                    raise ValueError("Verified proof effort differs")
                effort[mode].update(count)
            else:
                failed[mode].add(representative)
                if status != "bounded_inconclusive":
                    high = entry["high_mask"]
                    if (status != ("congruence_survivor" if modular else "exact_blocker")
                            or not anchored_mask(high) or not blocks(terms, low, high, graphs, modular)):
                        raise ValueError("A purported survivor fails the independently evaluated graphs")
            outcomes[mode][status] += 1
    if expected:
        raise ValueError("Some complete low-mask cases were skipped")
    conclusions = {}
    for label, failed_orbits in (("twelfth_root", failed["twelfth_root"]),
                                 ("arbitrary_dyadic", failed["twelfth_root"] | failed["higher_dyadic"])):
        closed = [r for r in planned if r["representative"] not in failed_orbits]
        if closed:
            conclusions[f"{label}_orbits"] = len(closed)
            conclusions[f"{label}_classes"] = sum(r["orbit_size"] for r in closed)
    if summary != {"status": "complete", "source_sha256": sha256(raw).hexdigest(),
                   "orbits_tested": len(planned), "low_masks_tested": len(records),
                   "outcomes": {mode: dict(counts) for mode, counts in outcomes.items()}, **conclusions}:
        raise ValueError("Summary does not match independently verified records")
    return {"verified": True, "independent_geometry": True, "independent_numerators": True,
            "effort": {mode: dict(counts) for mode, counts in effort.items()}, **summary}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.source, args.certificate), sort_keys=True))
