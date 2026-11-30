"""Test the common tripartition invariants behind consecutive Fourier orders."""

import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from math import comb, gcd, lcm
from pathlib import Path

from three_copy_bell_compression import augment_bell, cross_intervals, local_intervals, statistic
from three_copy_fine_budget import N, model
from three_copy_fourier_choi import attach, gram_model
from three_copy_high_trivial import LinearUpper, moment_values, recover, search, violation_report
from three_copy_swap_compression import augment, identities


PARTITIONS = tuple(sizes for sizes in combinations_with_replacement(range(6), 3) if sum(sizes) == N)
PIVOT_ORDERS = (10, 9, 8, 7)


def tripartition(k, j):
    return tuple(sorted((j, N - k, k - j)))


def fixed_value(sizes):
    return Fraction(1, 3**(2 * (N - sizes[-1])))


def energy_table(k):
    known = Fraction(0)
    unknown = [0] * len(PARTITIONS)
    for j in range(k + 1):
        sizes = tripartition(k, j)
        multiplicity = comb(k, j)
        if sizes in PARTITIONS:
            unknown[PARTITIONS.index(sizes)] += multiplicity
        else:
            known += multiplicity * fixed_value(sizes)
    return known, tuple(unknown)


def forms():
    from flint import fmpq_mat

    tables = [energy_table(k) for k in PIVOT_ORDERS]
    inverse = fmpq_mat([list(vector) for _, vector in tables]).inv()
    coefficients = [tuple(Fraction(str(inverse[i, j])) for j in range(len(tables))) for i in range(len(tables))]
    constants = [-sum(x * offset for x, (offset, _) in zip(vector, tables, strict=True)) for vector in coefficients]
    return coefficients, constants


def rational_bounds():
    """Intersect endpoints obtained when the same partition plays different roles."""
    intervals = {}

    def register(parts, lower, upper):
        coefficients = [Fraction(0)] * len(PARTITIONS)
        for sizes, factor in parts:
            if sizes in PARTITIONS:
                coefficients[PARTITIONS.index(sizes)] += factor
            else:
                fixed = factor * fixed_value(sizes)
                lower -= fixed
                upper -= fixed
        leading = next((x for x in coefficients if x), None)
        if leading is None:
            if not lower <= 0 <= upper:
                raise ValueError("A fixed tripartition violates a necessary bound")
            return
        normal = tuple(x / leading for x in coefficients)
        lower, upper = sorted((lower / leading, upper / leading))
        if normal in intervals:
            old_lower, old_upper = intervals[normal]
            lower, upper = max(lower, old_lower), min(upper, old_upper)
        if lower > upper:
            raise ValueError("A symmetric tripartition interval is inconsistent")
        intervals[normal] = lower, upper

    for k in range(6, N + 1):
        for j in range(k + 1):
            size = tripartition(k, j)
            register([(size, 1)], *local_intervals(N, k, j)["total"])
            if k < N:
                shifted = tripartition(k + 1, j + 1)
                register([(size, 1), (shifted, Fraction(-1, 9))], *cross_intervals(N, k, j)["total"])
    return dict(sorted(intervals.items()))


def combine_forms(normal, energies, offsets):
    factors = {k: sum(x * q[i] for x, q in zip(normal, energies, strict=True)) for i, k in enumerate(PIVOT_ORDERS)}
    return factors, sum(x * c for x, c in zip(normal, offsets, strict=True))


def inequalities():
    energies, offsets = forms()
    constraints = []
    for index, (normal, (lo, hi)) in enumerate(rational_bounds().items()):
        factors, constant = combine_forms(normal, energies, offsets)
        constraints.append(("tripartition_interval", index, factors, lo - constant, hi - constant))
    known, other = energy_table(6)
    factors, constant = combine_forms(other, energies, offsets)
    expression = {k: -factor for k, factor in factors.items()}
    expression[6] = Fraction(1)
    target = known + constant
    constraints.append(("tripartition_identity", 0, expression, target, target))
    return constraints


def incumbent_model(data):
    rows, column, _ = augment_bell(*attach(*gram_model(data)))
    return rows, column


def add_tripartition(rows, column):
    source = [(i, row.ss + row.aa, row.aa) for i, row in enumerate(rows)
              if not isinstance(row, LinearUpper) and row.swap_shape is None]
    added = []
    by_source = defaultdict(list)
    for kind, label, factors, lo, hi in inequalities():
        terms = {i: factors[k] * statistic(k, a, "total") for i, k, a in source if factors.get(k)}
        common = lcm(*(v.denominator for v in terms.values()))
        scaled = {i: int(v * common) for i, v in terms.items()}
        divisor = gcd(*scaled.values())
        for sign, bound in ((-1, lo), (1, hi)):
            position = len(rows) + len(added)
            added.append(LinearUpper(kind, (label, "lower" if sign < 0 else "upper"), sign * bound * common / divisor))
            for i, v in scaled.items():
                by_source[i].append((position, sign * (v // divisor)))

    def new_column(count):
        sums = defaultdict(int)
        for i, coefficient in column(count):
            yield i, coefficient
            for position, factor in by_source.get(i, ()):
                sums[position] += coefficient * factor
        for position, value in sums.items():
            if value:
                yield position, value

    return rows + added, new_column


def inferred_energies(rows, values):
    totals = defaultdict(Fraction)
    for row, value in zip(rows, values, strict=True):
        if not isinstance(row, LinearUpper) and row.swap_shape is None and row.ss + row.aa in PIVOT_ORDERS:
            k = row.ss + row.aa
            totals[k] += value * statistic(k, row.aa, "total")
    coefficients, constants = forms()
    return {",".join(map(str, size)): str(c + sum(a * totals[k] for a, k in zip(v, PIVOT_ORDERS, strict=True)))
            for size, c, v in zip(PARTITIONS, constants, coefficients, strict=True)}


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
    base_rows, base_column = incumbent_model(data)
    previous = json.loads(args.previous_law.read_text())["certificate"]
    weights, values = recover(previous, data, base_rows, base_column)
    if violation_report(base_rows, values)["total"]:
        raise ValueError("The archived law fails the cumulative constraints")
    rows, column = add_tripartition(base_rows, base_column)
    audit = violation_report(rows, moment_values(weights, rows, column))
    summary = {
        "witness_sha256": sha256(args.witness.read_bytes()).hexdigest(),
        "previous_law_sha256": sha256(args.previous_law.read_bytes()).hexdigest(),
        "unfixed_partitions": PARTITIONS,
        "distinct_tripartition_intervals": len(rational_bounds()),
        "tripartition_rows": len(rows) - len(base_rows),
        "previous_inferred_energies": inferred_energies(base_rows, values),
        "previous_law_audit": audit,
    }
    if args.verify:
        saved = json.loads(args.verify.read_text())
        summary = json.loads(json.dumps(summary))
        if any(saved[key] != value for key, value in summary.items()):
            raise ValueError("The archived tripartition audit did not replay")
        if saved["status"] == "exact_feasible":
            checked, values = recover(saved["certificate"], data, rows, column)
            checks = identities(checked)
            if (violation_report(rows, values)["total"] or checks["forbidden_cells_with_positive_mass"]
                    or checks["antipodal_equalities_violated"]):
                raise ValueError("The recovered law violates an interval or identity")
            if inferred_energies(rows, values) != saved["inferred_energies"]:
                raise ValueError("The recorded energies failed exact recovery")
        elif saved["status"] != "inconclusive":
            raise ValueError("Unexpected recorded outcome")
        print(json.dumps({**summary, "status": saved["status"], "verified": True}, sort_keys=True))
        return

    print(json.dumps(summary, sort_keys=True), flush=True)
    if audit["total"]:
        certificate, report = search(data, rows, column, args.seconds, condition_columns=True, solver_tolerance=1e-7)
    else:
        certificate, report = previous, {"status": "exact_feasible", "reused_previous_law": True}
    saved = {**summary, "status": "inconclusive", **report, "certificate": certificate}
    if certificate is not None:
        _, values = recover(certificate, data, rows, column)
        saved["inferred_energies"] = inferred_energies(rows, values)
    args.output.write_text(json.dumps(saved, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in saved.items() if k != "certificate"}, sort_keys=True))


if __name__ == "__main__":
    main()
