"""Solve the anchored cap-endpoint model with all full-copy PPT blocks."""

import argparse
from collections import defaultdict
from fractions import Fraction
import json
from math import comb
from pathlib import Path

from product_anchor import (
    LOCAL,
    check_inconsistent_equations,
    check_interval_endpoint,
    compositions,
    endpoint_coordinates,
    endpoint_model,
    equations,
    evaluate,
    ghz_coordinates,
    insert_count,
    multinomial,
    reduce_face,
    solve_psd,
    spin_rows,
    subtract_multiple,
    verify,
)
from product_anchor_ppt import check_ppt, transpose_weights, verify_local_transform


def transpose_forms(n, source_lookup):
    """Expand the coefficients after full-copy transpose as exact linear forms."""
    forms = defaultdict(dict)
    for count, mapping in source_lookup.items():
        if mapping is None:
            continue
        z, a, b, c, d, sym, alt = count
        source = multinomial(count)
        for sym_trace in range(sym + 1):
            for alt_trace in range(alt + 1):
                omega = sym_trace + alt_trace
                target = (a, z, b, c, omega, d, sym + alt - omega)
                multiplicity = source * comb(sym, sym_trace) * comb(alt, alt_trace)
                coefficient = Fraction(multiplicity, multinomial(target))
                coefficient *= Fraction(3, 2) ** sym_trace * Fraction(-1, 2) ** alt_trace
                insert_count(forms[target], source_lookup, count, coefficient)
    return {count: forms.get(count, {}) for count in compositions(n, LOCAL)}


def transpose_blocks(n, forms):
    count_order = list(forms)
    lookup = {count: (i, 1) if forms[count] else None for i, count in enumerate(count_order)}
    blocks = []
    for name, size, entries in spin_rows(n, lookup):
        expanded = []
        for entry in entries:
            row = {}
            for i, value in entry.items():
                subtract_multiple(row, forms[count_order[i]], -value)
            expanded.append(row)
        if any(expanded):
            blocks.append((("ppt", *name), size, expanded))
    return blocks


def compare_forms(n, lookup, weights, forms):
    """Compare the new symbolic map to the existing numeric rational contraction."""
    numeric = transpose_weights(lookup, weights)
    if any(evaluate(form, weights) != numeric[count] for count, form in forms.items()):
        raise ValueError("The exact linear transform disagrees with the witness contraction")
    if len(forms) != comb(n + LOCAL - 1, LOCAL - 1):
        raise ValueError("The transformed count patterns are incomplete")


def controls(lookup, forms, archived):
    local_checks = verify_local_transform()
    ghz_lookup, sigma, ghz_weights = ghz_coordinates()
    ghz_rows = equations(3, 1, sigma, ghz_lookup)
    ghz_forms = transpose_forms(3, ghz_lookup)
    compare_forms(3, ghz_lookup, ghz_weights, ghz_forms)
    ghz_blocks = transpose_blocks(3, ghz_forms)
    ghz = verify(ghz_rows, ghz_blocks, ghz_weights)
    if not ghz["verified"] or not check_ppt(3, ghz_lookup, ghz_weights)["ppt"]:
        raise ValueError("GHZ control failed the exact transposed model")
    compare_forms(11, lookup, archived, forms)
    previous = check_ppt(11, lookup, archived)
    if previous["ppt"] or previous["non_psd_blocks"] != 34:
        raise ValueError("The archived witness did not reproduce the documented PPT failure")
    return {"local_entries": local_checks, "ghz": ghz, "archived_non_psd": previous["non_psd_blocks"],
            "endpoint_coefficient_checks": len(forms)}


def model(archived_path):
    reps, lookup, _ = endpoint_coordinates()
    _, rows, original = endpoint_model()
    forms = transpose_forms(11, lookup)
    transposed = transpose_blocks(11, forms)
    prior = json.loads(archived_path.read_text())["endpoint"]["certificate"]
    if prior["type"] != "weights" or len(prior["weights"]) != len(reps):
        raise ValueError("Expected the archived rational endpoint witness")
    archived = list(map(Fraction, prior["weights"]))
    if not verify(rows, original, archived)["verified"]:
        raise ValueError("The archived rational endpoint control failed")
    checks = controls(lookup, forms, archived)
    if verify(rows, transposed, archived)["verified"]:
        raise ValueError("The assembled PPT model accepted the archived non-PPT witness")
    original = [(("original", *name), size, entries) for name, size, entries in original]
    report = {"variables": len(reps), "equations": len(rows), "original_psd_blocks": len(original),
              "ppt_psd_blocks": len(transposed), "controls": checks}
    return report, rows, original + transposed


def run(report, rows, blocks, seconds):
    width = report["variables"]
    effective, affine, contradiction = reduce_face(width, rows, blocks)
    report["facial_equations"] = len(effective) - len(rows)
    if contradiction is not None:
        if not check_inconsistent_equations(effective, contradiction):
            raise ValueError("Invalid exact facial inconsistency certificate")
        certificate = {"type": "equations", "multipliers": {str(i): str(v) for i, v in contradiction.items()}}
        return {**report, "status": "exact_infeasible", "certificate": certificate}
    report["free_variables"] = len({i for _, form in affine.values() for i in form})
    status, vector = solve_psd(width, rows, blocks, affine, seconds)
    if vector is None:
        return {**report, "status": "inconclusive", "solver": status}
    return {**report, "status": "exact_feasible", "solver": status,
            "interval_endpoint": check_interval_endpoint(vector),
            "certificate": {"type": "weights", "weights": [str(v) for v in vector]}}


def verify_report(report, rows, blocks, result):
    certificate = result["certificate"]
    if certificate["type"] == "weights" and result["status"] == "exact_feasible":
        vector = list(map(Fraction, certificate["weights"]))
        if len(vector) == report["variables"] and verify(rows, blocks, vector)["verified"]:
            return check_interval_endpoint(vector)
    elif certificate["type"] == "equations" and result["status"] == "exact_infeasible":
        effective, _, _ = reduce_face(report["variables"], rows, blocks)
        multipliers = {int(i): Fraction(v) for i, v in certificate["multipliers"].items()}
        if all(0 <= i < len(effective) for i in multipliers) and check_inconsistent_equations(effective, multipliers):
            return {"facial_equations": len(effective) - len(rows)}
    raise ValueError("The recorded endpoint certificate failed exact verification")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archived", type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=float, default=150)
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    report, rows, blocks = model(args.archived)
    if args.verify:
        saved = json.loads(args.verify.read_text())
        check = verify_report(report, rows, blocks, saved)
        print(json.dumps({**report, "verified": True, "status": saved["status"], "check": check}, sort_keys=True))
        return
    result = run(report, rows, blocks, args.seconds)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "certificate"}, sort_keys=True))


if __name__ == "__main__":
    main()
