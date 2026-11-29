"""Certify a rational Gram cone for the three-qutrit Fourier complement."""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from math import gcd, lcm, prod
from pathlib import Path

import numpy as np

from three_copy_fine_budget import model
from three_copy_high_trivial import LinearUpper, moment_columns, moment_values, recover, search, violation_report
from three_copy_realignment import multinomial
from three_copy_swap_compression import augment, identities, tightened_moments
from three_copy_two_site_fourier import (
    SWAP_BITS, combine, extend, fourier_model, inverse_table, ray_table,
)


@dataclass(frozen=True)
class GramTable:
    weights: tuple
    scalars: tuple
    blocks: tuple


def johnson_tables():
    sets = [[frozenset(j) for j in combinations(range(8), k)] for k in (3, 4)]
    triples, quadruples = sets
    incidence = np.array([[int(t <= q) for t in triples] for q in quadruples], dtype=np.int64)
    eye = np.eye(len(triples), dtype=np.int64)
    eye4 = np.eye(len(quadruples), dtype=np.int64)
    gram = incidence.T @ incidence
    spectrum = (20, 12, 6, 2)
    factors = {value: gram - value * eye for value in spectrum}
    test = eye
    for factor in factors.values():
        test = test @ factor
    if np.any(test):
        raise ValueError("The Johnson annihilator failed")
    complement = np.array([[int(not (i & j)) for j in quadruples] for i in quadruples], dtype=np.int64)
    projectors = []
    for j, v in enumerate(spectrum):
        others = [w for w in spectrum if w != v]
        numerator = eye
        for w in others:
            numerator = numerator @ factors[w]
        denominator = prod(v - w for w in others)
        lifted = incidence @ numerator @ incidence.T
        if not np.any(numerator) or not np.array_equal(complement @ lifted, (-1)**j * lifted):
            raise ValueError("Invalid incidence projection or complement sign")
        projectors.append((numerator, denominator, v, lifted))
    common = lcm(*(den * v for _, den, v, _ in projectors))
    residual = common * eye4
    for _, den, v, lifted in projectors:
        residual -= (common // (den * v)) * lifted
    if not np.any(residual) or not np.array_equal(complement @ residual, residual):
        raise ValueError("Invalid fourth-degree residual subspace")

    tables = []
    for parity in (0, 1):
        weights = tuple(range(parity, 9, 2))
        chars3, chars4 = [
            [np.array([(-1)**len(mask & j) for j in level], dtype=np.int64) for mask in (set(range(a)) for a in weights)]
            for level in sets
        ]
        scalars, blocks = [], []
        for j, (numerator, den, v, _) in enumerate(projectors):
            first = tuple(Fraction(int(x @ numerator @ x), den) for x in chars3)
            if j % 2 != parity:
                scalars.append(first)
                continue
            lifted_chars = [incidence.T @ y for y in chars4]
            cross = tuple(Fraction(2 * int(x @ numerator @ y), den) for x, y in zip(chars3, lifted_chars, strict=True))
            second = tuple(Fraction(int(y @ numerator @ y), den) for y in lifted_chars)
            blocks.append((first, cross, second))
        if parity == 0:
            scalars.append(tuple(Fraction(int(y @ residual @ y), common) for y in chars4))
        tables.append(GramTable(weights, tuple(scalars), tuple(blocks)))
    return tables


def primitive(vector):
    denominator = lcm(*(v.denominator for v in vector))
    integers = tuple(int(v * denominator) for v in vector)
    divisor = gcd(*integers)
    if not divisor:
        return integers
    return tuple(v // divisor for v in integers)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def cone_rays(table):
    rays = set()
    for ray in table.scalars:
        if any(ray):
            rays.add(primitive(ray))
    for block in table.blocks:
        slopes = ((1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (2, -1), (1, 2), (1, -2))
        for x, y in slopes:
            ray = primitive(tuple(dot((x*x, x*y, y*y), column) for column in zip(*block, strict=True)))
            if any(ray):
                if min(ray) < 0:
                    raise ValueError("A positive Gram ray has a negative energy coordinate")
                rays.add(ray)
    return tuple(sorted(rays))


def is_universal(normal, table):
    if any(dot(normal, scalar) < 0 for scalar in table.scalars):
        return False
    for a, b, c in table.blocks:
        aa, bb, cc = (dot(normal, column) for column in (a, b, c))
        if min(aa, cc) < 0 or 4 * aa * cc < bb**2:
            return False
    return True


def outside_triples():
    for triple in combinations_with_replacement(range(9), 3):
        trivial = sum(i < 2 for i in triple)
        if trivial == 3 or (trivial == 2 and max(triple) < 6):
            continue
        left, right = [sum(SWAP_BITS[i][side] for i in triple) % 2 for side in (0, 1)]
        if left == right:
            yield triple, left


def observations(triple, table):
    result = []
    for a in table.weights:
        count = list((8 - a, a) + (0,) * 7)
        for label in triple:
            count[label] += 1
        count = tuple(count)
        result.append((count, Fraction(6**(8 - a) * 3**a, multinomial(count))))
    return result


def cone_facets(rays):
    """Enumerate supporting normals of the finite rational ray cone exactly."""
    from flint import fmpz_mat

    dimension = len(rays[0])
    if fmpz_mat([list(ray) for ray in rays]).rank() != dimension:
        raise ValueError("The Gram rays do not span the observation space")
    normals = set()
    for basis in combinations(rays, dimension - 1):
        normal = primitive(tuple(Fraction((-1)**j * int(fmpz_mat(
            [list(row[:j] + row[j+1:]) for row in basis]
        ).det())) for j in range(dimension)))
        if not any(normal):
            continue
        values = [dot(normal, ray) for ray in rays]
        if min(values) >= 0:
            normals.add(normal)
        elif max(values) <= 0:
            normals.add(tuple(-v for v in normal))
    if not normals:
        raise ValueError("Failed to find any supporting facets")
    return tuple(sorted(normals))


def universal_outer_facets(normals, table):
    """Move each inner facet outward until the exact full-cone dual test passes."""
    valid = set()
    for normal in normals:
        lo, hi = Fraction(0), Fraction(max(map(abs, normal)))
        for _ in range(20):
            middle = (lo + hi) / 2
            if is_universal(tuple(v + middle for v in normal), table):
                hi = middle
            else:
                lo = middle
        candidate = primitive(tuple(v + hi for v in normal))
        if not is_universal(candidate, table):
            raise ValueError("An outward-shifted cut is not valid on the full cone")
        valid.add(candidate)
    return tuple(sorted(valid))


def cut_model(tables, normals, category):
    definitions = []
    for triple, parity in outside_triples():
        values = observations(triple, tables[parity])
        for j, normal in enumerate(normals[parity]):
            expression = {count: -coeff * scale for (count, scale), coeff in zip(values, normal, strict=True) if coeff}
            definitions.append((LinearUpper(category, (triple, j)), combine([(1, expression)])))
    return definitions


def prior_model(data):
    bounds = tightened_moments(data[2])
    two_site = fourier_model(inverse_table(ray_table()))
    return extend(bounds, moment_columns(bounds), two_site)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("previous_law", type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=float, default=155)
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")

    data = augment(model(args.witness))
    prior_rows, prior_column = prior_model(data)
    previous = json.loads(args.previous_law.read_text())["certificate"]
    weights, previous_values = recover(previous, data, prior_rows, prior_column)
    if violation_report(prior_rows, previous_values)["total"]:
        raise ValueError("The archived law fails its preceding constraints")

    tables = johnson_tables()
    rays = [cone_rays(table) for table in tables]
    normals = [cone_facets(group) for group in rays]
    definitions = cut_model(tables, normals, "three_site_inner")
    rows, column = extend(prior_rows, prior_column, definitions)
    previous_audit = violation_report(rows, moment_values(weights, rows, column))
    outer = [universal_outer_facets(group, table) for group, table in zip(normals, tables, strict=True)]
    outer_rows, outer_column = extend([], lambda _: (), cut_model(tables, outer, "three_site_necessary"))
    outer_audit = violation_report(outer_rows, moment_values(weights, outer_rows, outer_column))
    summary = {
        "witness_sha256": sha256(args.witness.read_bytes()).hexdigest(),
        "previous_law_sha256": sha256(args.previous_law.read_bytes()).hexdigest(),
        "outside_triples_by_parity": [sum(p == b for _, p in outside_triples()) for b in (0, 1)],
        "rational_rays_by_parity": [len(group) for group in rays],
        "facets_by_parity": [len(group) for group in normals],
        "universal_facets_by_parity": [len(group) for group in outer],
        "three_site_inner_rows": len(definitions),
        "three_site_necessary_audit_rows": len(outer_rows),
        "previous_law_inner_audit": previous_audit,
        "previous_law_necessary_audit": outer_audit,
    }
    if args.verify:
        saved = json.loads(args.verify.read_text())
        summary = json.loads(json.dumps(summary))
        if any(saved[key] != value for key, value in summary.items()):
            raise ValueError("The archived three-site audit failed to replay")
        if saved["status"] == "exact_feasible":
            checked, values = recover(saved["certificate"], data, rows, column)
            checks = identities(checked)
            if (violation_report(rows, values)["total"] or checks["forbidden_cells_with_positive_mass"]
                    or checks["antipodal_equalities_violated"]):
                raise ValueError("The exact certificate fails a Fourier or compression check")
        elif saved["status"] != "inconclusive":
            raise ValueError("Unknown result status")
        print(json.dumps({**summary, "status": saved["status"], "verified": True}, sort_keys=True))
        return

    print(json.dumps(summary, sort_keys=True), flush=True)
    if previous_audit["total"]:
        certificate, report = search(data, rows, column, args.seconds, condition_columns=True, solver_tolerance=1e-8)
    else:
        certificate, report = previous, {"status": "exact_feasible", "reused_previous_law": True}
    saved = {**summary, "status": "inconclusive", **report, "certificate": certificate}
    args.output.write_text(json.dumps(saved, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in saved.items() if k != "certificate"}, sort_keys=True))


if __name__ == "__main__":
    main()
