"""Test exact Fourier energy constraints with a two-qutrit complement."""

import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from math import comb, gcd, lcm, prod
from pathlib import Path

from three_copy_fine_budget import model
from three_copy_high_trivial import LinearUpper, moment_columns, recover, search, violation_report
from three_copy_realignment import multinomial
from three_copy_swap_compression import augment, identities, tightened_moments


EIGENVALUES = (20, 11, 4, -1, -4)
EVEN_WEIGHTS = (0, 2, 4, 6, 8)
SWAP_BITS = ((0, 0), (1, 1), (0, 0), (1, 1), (0, 1), (1, 0), (0, 0), (0, 1), (1, 0))


def johnson_action(a, vector, shift):
    """Apply the Johnson adjacency minus a scalar, grouped by intersection size."""
    output = [0] * 5
    for h in range(max(0, a - 5), min(a, 4) + 1):
        down = h * (5 - a + h)
        up = (4 - h) * (a - h)
        output[h] = (20 - down - up - shift) * vector[h]
        if down:
            output[h] += down * vector[h - 1]
        if up:
            output[h] += up * vector[h + 1]
    return output


def ray_table():
    # A delta vector at a fixed 4-subset determines the operator by transitivity.
    delta = [0, 0, 0, 0, 1]
    for eigenvalue in EIGENVALUES:
        delta = johnson_action(4, delta, eigenvalue)
    if any(delta):
        raise ValueError("The exact Johnson adjacency annihilator failed")
    table = []
    character = [1, -1, 1, -1, 1]
    for a in EVEN_WEIGHTS:
        row = []
        for eigenvalue in EIGENVALUES:
            other = [value for value in EIGENVALUES if value != eigenvalue]
            vector = character
            for value in other:
                vector = johnson_action(a, vector, value)
            numerator = sum(comb(a, h) * comb(9 - a, 4 - h) * character[h] * vector[h] for h in range(5))
            row.append(Fraction(numerator, prod(eigenvalue - value for value in other)))
        if sum(row) != comb(9, 4) or any(value < 0 for value in row):
            raise ValueError("Invalid exact projection lengths in the Johnson table")
        table.append(row)
    return table


def inverse_table(table):
    from flint import fmpq_mat

    size = len(table)
    matrix = fmpq_mat(size, size, [str(value) for row in table for value in row])
    inverse = matrix.inv()
    return [[Fraction(str(inverse[i, j])) for j in range(size)] for i in range(size)]


def label_count(a, pair):
    count = [9 - a, a] + [0] * 7
    for label in pair:
        count[label] += 1
    return tuple(count)


def energy_coefficients(pair, inverse):
    ket, bra = (x ^ y for x, y in zip(*(SWAP_BITS[i] for i in pair), strict=True))
    if ket != bra:
        raise ValueError("The local pair changes the global swap parity")
    weights = EVEN_WEIGHTS if ket == 0 else tuple(9 - a for a in EVEN_WEIGHTS)
    entries = [(label_count(a, pair), Fraction(6**(9 - a) * 3**a, multinomial(label_count(a, pair))))
               for a in weights]
    return [{count: scale * factor for (count, scale), factor in zip(entries, row, strict=True) if factor}
            for row in inverse]


def combine(expressions):
    total = defaultdict(Fraction)
    for factor, expression in expressions:
        for count, value in expression.items():
            total[count] += factor * value
    common = lcm(*(value.denominator for value in total.values()))
    integers = {count: int(value * common) for count, value in total.items() if value}
    divisor = gcd(*integers.values())
    if not divisor:
        raise ValueError("Unexpected identically zero linear constraint")
    return {count: value // divisor for count, value in integers.items()}


def fourier_model(inverse):
    energies = {}
    for pair in combinations_with_replacement(range(9), 2):
        i, j = pair
        if j < 2 or (i < 2 and j < 6):
            continue
        if (SWAP_BITS[i][0] ^ SWAP_BITS[i][1]) == (SWAP_BITS[j][0] ^ SWAP_BITS[j][1]):
            energies[pair] = energy_coefficients(pair, inverse)
    definitions = []
    for pair, rows in energies.items():
        for j, row in enumerate(rows):
            definitions.append((LinearUpper("energy", (pair, j)), combine([(-1, row)])))

    pairs = [(i, i) for i in (2, 3, 4, 5)]
    scales = (25, 1, 9, 9)  # Sixteen times the squared two-site trace-map singular values.
    for j in range(len(EIGENVALUES)):
        for singled in range(len(pairs)):
            terms = [((1 if i == singled else -3) * scale, energies[pair][j])
                     for i, (pair, scale) in enumerate(zip(pairs, scales, strict=True))]
            definitions.append((LinearUpper("partial_trace", (pairs[singled], j)), combine(terms)))
    return definitions


def extend(previous_rows, previous_column, definitions):
    index = defaultdict(list)
    for row, (_, expression) in enumerate(definitions, start=len(previous_rows)):
        for count, coefficient in expression.items():
            index[count].append((row, coefficient))

    def column(count):
        yield from previous_column(count)
        yield from index.get(count, ())

    return previous_rows + [row for row, _ in definitions], column


def audit(definitions, weights):
    result = {}
    for row, expression in definitions:
        value = sum(coefficient * weights.get(count, 0) for count, coefficient in expression.items())
        if value > 0:
            violations = result.setdefault(row.category, {"count": 0, "first": None})
            violations["count"] += 1
            if violations["first"] is None:
                violations["first"] = {"label": row.label, "signed_value": str(value)}
    return {**result, "total": sum(v["count"] for v in result.values())}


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
    previous = json.loads(args.previous_law.read_text())["certificate"]
    previous_rows = tightened_moments(data[2])
    previous_column = moment_columns(previous_rows)
    weights, values = recover(previous, data, previous_rows, previous_column)
    if violation_report(previous_rows, values)["total"]:
        raise ValueError("The archived law fails a previous interval")
    table = ray_table()
    definitions = fourier_model(inverse_table(table))
    rows, column = extend(previous_rows, previous_column, definitions)
    counts = {name: sum(row.category == name for row, _ in definitions) for name in ("energy", "partial_trace")}
    summary = {
        "witness_sha256": sha256(args.witness.read_bytes()).hexdigest(),
        "previous_law_sha256": sha256(args.previous_law.read_bytes()).hexdigest(),
        "fourier_rows": counts,
        "johnson_ray_table": [[str(value) for value in row] for row in table],
        "previous_law_audit": audit(definitions, weights),
    }
    if args.verify:
        saved = json.loads(args.verify.read_text())
        summary = json.loads(json.dumps(summary))
        if any(saved[key] != value for key, value in summary.items()):
            raise ValueError("The archived Fourier audit failed to replay")
        if saved["status"] == "exact_feasible":
            checked, values = recover(saved["certificate"], data, rows, column)
            checks = identities(checked)
            if (violation_report(rows, values)["total"] or audit(definitions, checked)["total"]
                    or checks["forbidden_cells_with_positive_mass"] or checks["antipodal_equalities_violated"]):
                raise ValueError("The exact Fourier certificate violates at least one constraint")
        elif saved["status"] != "inconclusive":
            raise ValueError("Unknown recorded status")
        print(json.dumps({**summary, "status": saved["status"], "verified": True}, sort_keys=True))
        return

    print(json.dumps(summary, sort_keys=True), flush=True)
    if summary["previous_law_audit"]["total"]:
        certificate, report = search(data, rows, column, args.seconds, condition_columns=True, solver_tolerance=1e-8)
    else:
        certificate, report = previous, {"status": "exact_feasible", "reused_previous_law": True}
    saved = {**summary, "status": "inconclusive", **report, "certificate": certificate}
    args.output.write_text(json.dumps(saved, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in saved.items() if k != "certificate"}, sort_keys=True))


if __name__ == "__main__":
    main()
