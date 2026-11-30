"""Check single-copy partial-trace equalities on the two-qutrit complement."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from three_copy_fine_budget import model
from three_copy_high_trivial import LinearUpper, recover, search, violation_report
from three_copy_realignment import multinomial
from three_copy_swap_compression import augment, identities
from three_copy_tripartition_gap import model_with_gap
from three_copy_two_site_fourier import (
    EVEN_WEIGHTS, SWAP_BITS, combine, energy_coefficients, extend, inverse_table, label_count, ray_table,
)


def pairs():
    """Local a labels, fixed b label, and ratio of squared trace-map gains."""
    yield 0, 1, 6, 2
    for other in (2, 3, 6):
        yield 2, 3, other, 5
    for other in (4, 5, 7, 8):
        yield 4, 5, other, 1


def normalized_cell(weight, pair):
    count = label_count(weight, pair)
    return {count: Fraction(6**(9 - weight) * 3**weight, multinomial(count))}


def definitions():
    rows = []
    for x, y, other, gain in pairs():
        for even_weight in EVEN_WEIGHTS:
            parity = SWAP_BITS[x][0] ^ SWAP_BITS[other][0]
            weight = 9 - even_weight if parity else even_weight
            terms = [(gain, normalized_cell(weight, (x, other))),
                     (-1, normalized_cell(9 - weight, (y, other)))]
            coefficients = combine(terms)
            for sign in (1, -1):
                row = LinearUpper("half_trace", (x, y, other, weight, sign))
                rows.append((row, {count: sign * value for count, value in coefficients.items()}))
    return rows


def johnson_audit(weights):
    """Reconstruct energies independently in the Johnson spectral basis."""
    inverse = inverse_table(ray_table())
    failures = []
    for x, y, other, gain in pairs():
        first = energy_coefficients((x, other), inverse)
        second = energy_coefficients((y, other), inverse)
        for level, (a, b) in enumerate(zip(first, second, strict=True)):
            left = gain * sum(value * weights.get(count, 0) for count, value in a.items())
            right = sum(value * weights.get(count, 0) for count, value in b.items())
            if left != right:
                failures.append((x, y, other, level))
    return failures


def trace_map_controls():
    """Contract the six normalized trace sectors using explicit integer matrices."""
    from flint import fmpz_mat

    identity = fmpz_mat(9, 9, [int(i == j) for i in range(9) for j in range(9)])
    swap = fmpz_mat(9, 9, [int(i == 3 * (j % 3) + j // 3) for i in range(9) for j in range(9)])
    diagonal = (1, -1, 0)
    operator = fmpz_mat(9, 9, [diagonal[i // 3] if i == j else 0 for i in range(9) for j in range(9)])

    def gain(matrix):
        numerator = sum(sum(int(matrix[3 * a + r, 3 * b + r]) for r in range(3))**2
                        for a in range(3) for b in range(3))
        denominator = sum(int(matrix[i, j])**2 for i in range(9) for j in range(9))
        return Fraction(numerator, denominator)

    trivial = [gain(identity + sign * swap) for sign in (1, -1)]
    adjoint = [gain((identity + a * swap) * operator * (identity + b * swap))
               for a, b in ((1, 1), (-1, -1), (1, -1), (-1, 1))]
    if trivial != [2, 1] or adjoint != [Fraction(x, 4) for x in (5, 1, 3, 3)]:
        raise ValueError("The trace-map gains failed explicit contraction")
    return [str(value) for value in trivial + adjoint]


def check(certificate, data, rows, column):
    weights, values = recover(certificate, data, rows, column)
    checks = identities(weights)
    if checks["forbidden_cells_with_positive_mass"] or checks["antipodal_equalities_violated"]:
        raise ValueError("The law violates a swap-compression identity")
    return weights, violation_report(rows, values)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("archive", type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=float, default=155)
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")

    data = augment(model(args.witness))
    previous_rows, previous_column = model_with_gap(data)
    constraints = definitions()
    rows, column = extend(previous_rows, previous_column, constraints)
    previous = json.loads(args.archive.read_text())["certificate"]
    weights, violations = check(previous, data, rows, column)
    half_trace_failures = violations.get("half_trace", {}).get("count", 0)
    if violations["total"] != half_trace_failures:
        raise ValueError("The archive violates a previously certified relation")
    spectral_failures = johnson_audit(weights)
    if bool(half_trace_failures) != bool(spectral_failures):
        raise ValueError("The word and spectral audits disagree")

    report = {
        "witness_sha256": sha256(args.witness.read_bytes()).hexdigest(),
        "archive_sha256": sha256(args.archive.read_bytes()).hexdigest(),
        "squared_trace_map_gains": trace_map_controls(),
        "equalities": len(constraints) // 2,
        "archived_word_audit": violations,
        "archived_johnson_audit": {"violations": len(spectral_failures), "first": next(iter(spectral_failures), None)},
    }

    def verify_replacement(certificate):
        replacement, failures = check(certificate, data, rows, column)
        if failures["total"] or johnson_audit(replacement):
            raise ValueError("The replacement law violates a cumulative relation")

    if args.verify:
        saved = json.loads(args.verify.read_text())
        if any(saved[key] != value for key, value in json.loads(json.dumps(report)).items()):
            raise ValueError("The archived audit did not replay")
        if saved["status"] == "exact_feasible":
            verify_replacement(saved["certificate"])
        elif saved["status"] != "inconclusive" or saved["certificate"] is not None:
            raise ValueError("Unexpected recorded status")
        print(json.dumps({**report, "status": saved["status"], "verified": True}, sort_keys=True))
        return

    print(json.dumps(report, sort_keys=True), flush=True)
    if half_trace_failures:
        certificate, fit = search(data, rows, column, args.seconds, condition_columns=True, solver_tolerance=1e-7)
    else:
        certificate, fit = previous, {"status": "exact_feasible", "reused_prior_law": True}
    if certificate is not None:
        verify_replacement(certificate)
    output = {**report, "status": "inconclusive", **fit, "certificate": certificate}
    args.output.write_text(json.dumps(output, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: value for key, value in output.items() if key != "certificate"}, sort_keys=True))


if __name__ == "__main__":
    main()
