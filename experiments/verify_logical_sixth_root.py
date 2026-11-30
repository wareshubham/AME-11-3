"""Verify binary proof-tree coverage and independently count direct-search leaves."""

import argparse
from collections import Counter
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from verify_logical_prime_power_phases import ANCHORS, POINTS, index, lines, matrix_graph, shift, ternary


VARIABLES = 26
RIGHT = 1 << VARIABLES
MASK = RIGHT - 1
DIRECTIONS = sorted((a for a in POINTS if any(a) and next(v for v in a if v) == 1), key=index)
ORDERED_POINTS = sorted(POINTS, key=index)
ROOTS = ((1, 0), (0, 1), (-1, -1))


def independent_geometry():
    return [tuple(27*i + index(b) for i, b in enumerate(matrix_graph(code, DIRECTIONS))) for code in range(729)]


def phase_data(representative, graphs):
    table = dict.fromkeys(POINTS, 0)
    free = (x for x in ORDERED_POINTS if index(x) not in ANCHORS)
    table.update(zip(free, ternary(representative, 17), strict=True))
    equations = {}
    terms = {}
    for k, a in enumerate(DIRECTIONS):
        negative_a = tuple(-x % 3 for x in a)
        for b in ORDERED_POINTS:
            ray = 27*k + index(b)
            phase = {x: (table[x] - table[shift(x, a)] + sum(p*q for p,q in zip(b,x,strict=True))) % 3
                     for x in POINTS}
            u, v = (sum(ROOTS[phase[x]][j] for x in POINTS) for j in (0, 1))
            if u % 2 or v % 2:
                continue
            conditions = []
            for j, value in enumerate((u,v)):
                # Flip one coordinate at a time to read the mod-4 linear coefficient.
                mask = 0
                for x in ORDERED_POINTS[1:]:
                    prior = shift(x, negative_a)
                    if (ROOTS[phase[x]][j] + ROOTS[phase[prior]][j]) % 2:
                        mask |= 1 << (index(x)-1)
                conditions.append(mask | ((value//2 % 2)*RIGHT))
            equations[ray] = conditions
            terms[ray] = phase
    candidates = sorted({tuple(r for r in graph if r in equations) for graph in graphs}, key=lambda g:(len(g),g))
    minimal = []
    for clause in candidates:
        if not any(set(smaller).issubset(clause) for smaller in minimal):
            minimal.append(clause)
    if not minimal or not minimal[0]:
        raise ValueError("This was not a modulo-two exception")
    return equations, terms, minimal


def restrict(low_pivots, conditions):
    rows = list(low_pivots)
    for equation in conditions:
        for i, row in enumerate(rows):
            if equation & (1 << i):
                equation ^= row
        coefficients = equation & MASK
        if not coefficients:
            if equation:
                return None
            continue
        pivot_bit = coefficients & -coefficients
        index = pivot_bit.bit_length() - 1
        for i in range(index):
            if rows[i] & pivot_bit:
                rows[i] ^= equation
        rows[index] = equation
    return tuple(rows)


def exact_zero(ray, sign, terms):
    phase = terms[ray]
    a = DIRECTIONS[ray//27]
    u = v = 0
    for x in POINTS:
        bit = ((sign >> index(x)) ^ (sign >> index(shift(x,a)))) & 1
        du, dv = ROOTS[phase[x]]
        u += (-1)**bit * du
        v += (-1)**bit * dv
    return u == v == 0


def leaf_assignments(rows):
    free = [i for i,row in enumerate(rows) if not row]
    for values in product((0, 1),repeat=len(free)):
        base = sum(value << i for i,value in zip(free,values,strict=True))
        constants = sum(1 << i for i,row in enumerate(rows) if row and
                        ((row & base).bit_count() % 2) != (row >> VARIABLES))
        yield (base | constants) << 1


def verify_tree(tree, rows, equations, terms, clauses, totals):
    totals["nodes"] += 1
    if tree is None:
        for sign in leaf_assignments(rows):
            totals["exact_sign_checks"] += 1
            if all(any(exact_zero(r,sign,terms) for r in clause) for clause in clauses):
                raise ValueError("A purported exclusion leaf contains a blocker")
        return
    graph, children = tree
    if type(graph) is not int or not 0 <= graph < len(clauses):
        raise ValueError("Invalid proof graph")
    domain = {r: restrict(rows,equations[r]) for r in clauses[graph]}
    expected = {model for model in domain.values() if model is not None}
    resolved = set()
    for ray, subtree in children:
        submodel = domain.get(ray)
        if submodel is None or submodel in resolved or submodel == rows:
            raise ValueError("Invalid or duplicate submodel in proof tree")
        resolved.add(submodel)
        verify_tree(subtree, submodel, equations, terms, clauses, totals)
    if resolved != expected:
        raise ValueError("A branch did not cover all possible Weyl zeros")


def zero_derivative_count(ray, terms):
    phase = terms[ray]
    a = DIRECTIONS[ray//27]
    distributions = Counter({(0,0):1})
    for line in lines(a):
        x, y, z = line
        choices = Counter()
        for signs in product((1,-1),repeat=2):
            on_line = {x:1,y:signs[0],z:signs[1]}
            value = tuple(sum(on_line[w]*on_line[shift(w,a)]*ROOTS[phase[w]][j] for w in line)
                          for j in (0,1))
            choices[value] += 1
        next_distribution = Counter()
        for (u,v), frequency in distributions.items():
            for (du,dv), count in choices.items():
                next_distribution[u+du,v+dv] += count*frequency
        distributions = next_distribution
    if sum(distributions.values()) != 4**9:
        raise ValueError("Translation-line counts do not cover the derivative patterns")
    return distributions[0,0]


def verify(modular_path, affine_path, direct_path):
    modular = json.loads(modular_path.read_text())
    residual = {x["representative"]:x["orbit_size"] for x in modular["records"] if x["graphs"]["2"] is None}
    raw = gzip.decompress(affine_path.read_bytes())
    *affine, affine_summary = map(json.loads, raw.splitlines())
    *direct, direct_summary = map(json.loads, direct_path.read_bytes().splitlines())
    if (len(affine) != len(residual) or len(direct) != 12 or len(residual) != 119
            or affine_summary["outcomes"] != {"excluded":107,"bounded_inconclusive":12}
            or direct_summary["outcomes"] != {"excluded":119}
            or direct_summary["first_pass_uncompressed_sha256"] != sha256(raw).hexdigest()
            or direct_summary["modular_certificate_sha256"] != sha256(modular_path.read_bytes()).hexdigest()):
        raise ValueError("Unexpected run summaries")
    affine_by_rep = {r["representative"]:r for r in affine}
    direct_by_rep = {r["representative"]:r for r in direct}
    if (affine_by_rep.keys() != residual.keys() or
            direct_by_rep.keys() != {i for i,r in affine_by_rep.items() if r["status"] != "excluded"}):
        raise ValueError("Residual orbits failed to match")
    graphs = independent_geometry()
    totals = Counter(nodes=0, exact_sign_checks=0, direct_sign_checks=0, direct_zero_derivatives=0)
    for rep, size in residual.items():
        equations, terms, clauses = phase_data(rep,graphs)
        record = affine_by_rep[rep]
        if record["orbit_size"] != size or record["clauses"] != len(clauses):
            raise ValueError("Wrong geometry for residual orbit")
        if record["status"] == "excluded":
            counts = Counter()
            verify_tree(record["tree"], (0,)*VARIABLES, equations, terms, clauses, counts)
            if any(counts[key] != record[key] for key in ("nodes","exact_sign_checks")):
                raise ValueError("Proof-tree totals did not replay")
            totals.update(counts)
        else:
            record = direct_by_rep[rep]
            if record["orbit_size"] != size or record["status"] != "excluded":
                raise ValueError("A direct orbit lacks an exclusion")
            count = sum(zero_derivative_count(ray,terms) for ray in clauses[0])
            if count != record["zero_derivatives"] or count*256 != record["exact_sign_checks"]:
                raise ValueError("Direct-search leaf counts failed independent replay")
            totals["direct_zero_derivatives"] += count
            totals["direct_sign_checks"] += count*256
    if any(totals[key] != direct_summary[key] for key in ("direct_sign_checks","direct_zero_derivatives")):
        raise ValueError("Unexpected direct-search total")
    return {"verified":True,"affine_trees":107,"direct_orbits":12,**totals}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modular", type=Path)
    parser.add_argument("affine", type=Path)
    parser.add_argument("direct", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.modular,args.affine,args.direct),sort_keys=True))
