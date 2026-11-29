"""Test swap-cylinder and antipodal constraints on the archived count law."""

import argparse
from dataclasses import replace
from fractions import Fraction
from hashlib import sha256
import json
from math import comb
from pathlib import Path

from three_copy_fine_budget import N, model, shape
from three_copy_high_trivial import (
    capped_squares, moment_columns, moments, recover, search, violation_report,
)
from three_copy_realignment import multinomial
from three_copy_swap_realignment import per_swap_word


def cylinder_cap(s, a):
    complement = N - s - a
    degree = 5 - complement
    anti = min(a, degree)
    sym = degree - anti
    return Fraction(2**sym, 3**degree * 9**complement)


def antipodal_cap(a, swap):
    # On a one-qutrit complement the odd sector is entirely scalar.
    q = swap[a + a % 2]
    rank = 3 if a % 2 else 6
    center = q / rank
    if a % 2:
        return q * center
    b = 10 - a
    other = swap[b] / rank
    lo = max(-center, other - cylinder_cap(a, b))
    hi = min(other, cylinder_cap(b, a) - center)
    if not lo <= 0 <= hi:
        raise ValueError("The centered spectral interval must contain zero")
    return q * center + (capped_squares(-rank * lo, hi - lo) - rank * lo**2 if lo < hi else 0)


def tightened_moments(shapes):
    rows = []
    swap = per_swap_word(N)
    for row in moments(shapes):
        s, a, key = row.ss, row.aa, row.swap_shape
        t = N - s - a
        cap = cylinder_cap(s, a)
        rank = 6**s * 3**a
        if key is None:
            trace = sum(comb(t, i) * swap[a + i] for i in range(t + 1))
            upper = capped_squares(trace, cap)
            multiplicity = multinomial((s, a, t))
        else:
            ss, aa, sa, aas = key
            ket, bra = aa + aas, aa + sa
            q, p = swap[ket], swap[bra]
            if sa or aas:
                ranks = [min(rank, 6**(t - j) * 3**j) for j in (ket - a, bra - a)]
                upper = min(q * p, cap * q - q**2 / ranks[0], cap * p - p**2 / ranks[1])
            else:
                upper = capped_squares(q, cap)
            multiplicity = multinomial(key) * comb(ss, s) * comb(aa, a)
        if t == 1:
            upper = min(upper, antipodal_cap(a, swap))
        upper = min(row.upper, Fraction(multiplicity, rank) * upper)
        if upper < row.lower:
            raise ValueError("A tightened moment interval is inconsistent")
        rows.append(replace(row, upper=upper))
    return rows


def forbidden(count):
    return sum(count[:2]) == 10 and any(count[2:6])


def other_count(a):
    return 10 - a, a, 0, 0, 0, 0, 1, 0, 0


def complement_rows():
    for a in (0, 2, 4):
        count = other_count(a)
        yield shape(count), count, other_count(10 - a), 2**(10 - 2*a)


def augment(data):
    cells, lower, shapes, original_column, targets, residual = data
    rows = list(complement_rows())
    base = len(targets)
    new_targets = targets + [shapes[s] for s, _, _, _ in rows]

    def column(count):
        yield from original_column(count)
        sig = shape(count)
        for i, (anchor, first, second, coefficient) in enumerate(rows):
            value = int(sig == anchor) + coefficient * int(count == first) - int(count == second)
            if value:
                yield base + i, value

    new_residual = residual + new_targets[base:]
    for count, mass in lower.items():
        for i, value in column(count):
            if i >= base:
                new_residual[i] -= value * mass
    return [count for count in cells if not forbidden(count)], lower, shapes, column, new_targets, new_residual


def identities(weights):
    zeros = [{"count": count, "mass": str(weight)}
             for count, weight in sorted(weights.items()) if weight and forbidden(count)]
    antipodal = []
    for _, first, second, coefficient in complement_rows():
        left = coefficient * weights.get(first, 0)
        right = weights.get(second, 0)
        if left != right:
            antipodal.append({"first_count": first, "second_count": second, "first_factor": coefficient,
                              "left": str(left), "right": str(right)})
    return {"forbidden_cells_with_positive_mass": len(zeros), "antipodal_equalities_violated": len(antipodal),
            "first_forbidden_cell": next(iter(zeros), None), "first_antipodal_violation": next(iter(antipodal), None)}


def checked_fit(certificate, data, rows, high_column):
    weights, values = recover(certificate, data, rows, high_column)
    report = identities(weights)
    if report["forbidden_cells_with_positive_mass"] or report["antipodal_equalities_violated"]:
        raise ValueError("The recovered law fails a compression identity")
    if violation_report(rows, values)["total"]:
        raise ValueError("The recovered law fails a tightened moment interval")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("previous_law", type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=float, default=155)
    parser.add_argument("--condition-columns", action="store_true")
    parser.add_argument("--solver-tolerance", type=float, default=1e-9)
    args = parser.parse_args()
    if args.seconds <= 0 or args.solver_tolerance <= 0:
        parser.error("--seconds and --solver-tolerance must be positive")

    data = model(args.witness)
    _, lower, shapes, _, _, _ = data
    prior_rows = moments(shapes)
    rows = tightened_moments(shapes)
    high_column = moment_columns(rows)
    previous = json.loads(args.previous_law.read_text())["certificate"]
    weights, values = recover(previous, data, prior_rows, high_column)
    if violation_report(prior_rows, values)["total"]:
        raise ValueError("The previous law fails its original intervals")
    augmented = augment(data)
    summary = {
        "witness_sha256": sha256(args.witness.read_bytes()).hexdigest(),
        "previous_law_sha256": sha256(args.previous_law.read_bytes()).hexdigest(),
        "interval_rows": len(rows),
        "strictly_tighter_upper_bounds": sum(new.upper < old.upper for old, new in zip(prior_rows, rows, strict=True)),
        "forbidden_free_cells": len(data[0]) - len(augmented[0]),
        "antipodal_equalities": len(list(complement_rows())),
        "previous_law_interval_audit": violation_report(rows, values),
        "previous_law_identity_audit": identities(weights),
    }
    forced_zero_violation = next((c for c in lower if forbidden(c) and lower[c] > 0), None)
    if args.verify:
        saved = json.loads(args.verify.read_text())
        summary = json.loads(json.dumps(summary))
        if any(saved[key] != value for key, value in summary.items()):
            raise ValueError("The stored audit does not match")
        if saved["status"] == "exact_feasible":
            checked_fit(saved["certificate"], augmented, rows, high_column)
        elif saved["status"] == "exact_infeasible_for_archived_witness":
            if forced_zero_violation is None or count_list(forced_zero_violation) != saved["certificate"]:
                raise ValueError("The archived forced-zero contradiction does not replay")
        elif saved["status"] != "inconclusive":
            raise ValueError("Unknown result status")
        print(json.dumps({**summary, "status": saved["status"], "audit_verified": True}, sort_keys=True))
        return

    print(json.dumps(summary, sort_keys=True), flush=True)
    if forced_zero_violation is not None:
        certificate = count_list(forced_zero_violation)
        report = {"status": "exact_infeasible_for_archived_witness"}
    else:
        certificate, report = search(augmented, rows, high_column, args.seconds,
                                     condition_columns=args.condition_columns, solver_tolerance=args.solver_tolerance)
        if certificate is not None:
            checked_fit(certificate, augmented, rows, high_column)
    result = {**summary, "status": "inconclusive", **report, "certificate": certificate}
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "certificate"}, sort_keys=True))


def count_list(count):
    return {"positive_demand_on_forbidden_count": list(count)}


if __name__ == "__main__":
    main()
