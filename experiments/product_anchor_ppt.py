"""Check the entire first-copy partial transpose of an anchored witness."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from math import comb, prod
from pathlib import Path

from product_anchor import (
    LOCAL,
    check_psd,
    compositions,
    endpoint_coordinates,
    endpoint_model,
    evaluate,
    ghz_coordinates,
    local_twirl,
    multinomial,
    spin_rows,
    triangular_positions,
    verify,
)


SOURCE_NORMS_SQUARED = (1, 2, 2, 2, 2, 12, 4)
TARGET_TRACES = (2, 1, 0, 0, 2, 2, 3)


def target_entries(a, b, c, d):
    """Entries of the conjugate-first local invariant basis."""
    row_zero, col_zero = not (a or b), not (c or d)
    row_pair, col_pair = a == b != 0, c == d != 0
    omega_outer = int(row_pair and col_pair)
    return (
        int(a == c != 0 and b == d == 0),
        int(row_zero and col_zero),
        int(row_zero and col_pair),
        int(row_pair and col_zero),
        omega_outer,
        int(b == d != 0 and a == c == 0),
        int(a == c != 0 and b == d != 0) - Fraction(omega_outer, 2),
    )


def verify_local_transform():
    maps = (
        [(1, 1)],
        [(0, 1)],
        [(2, 1)],
        [(3, 1)],
        [(5, 1)],
        [(4, Fraction(3, 2)), (6, 1)],
        [(4, -Fraction(1, 2)), (6, 1)],
    )
    count = 0
    for a, b, c, d in product(range(3), repeat=4):
        transposed = dict(local_twirl(c, b, a, d))
        entries = target_entries(a, b, c, d)
        for index, terms in enumerate(maps):
            expected = transposed.get(index, 0) * SOURCE_NORMS_SQUARED[index]
            if sum(factor * entries[target] for target, factor in terms) != expected:
                raise ValueError(f"Invalid partial-transpose basis transformation at {index}")
            count += 1
    return count


def transpose_weights(lookup, vector):
    """Count convolution for the local partial transpose on every site."""
    values = defaultdict(Fraction)
    for count, mapping in lookup.items():
        if mapping is None:
            continue
        i, sign = mapping
        source = sign * vector[i] * multinomial(count)
        if not source:
            continue
        z, a, b, c, d, sym, alt = count
        for sym_trace in range(sym + 1):
            for alt_trace in range(alt + 1):
                omega = sym_trace + alt_trace
                target = (a, z, b, c, omega, d, sym + alt - omega)
                coefficient = comb(sym, sym_trace) * comb(alt, alt_trace)
                coefficient *= Fraction(3, 2) ** sym_trace * Fraction(-1, 2) ** alt_trace
                values[target] += source * coefficient / multinomial(target)
    return values


def check_ppt(n, source_lookup, source_vector):
    values = transpose_weights(source_lookup, source_vector)
    trace = sum(multinomial(count) * value * prod(t ** c for t, c in zip(TARGET_TRACES, count))
                for count, value in values.items())
    if trace != 1:
        raise ValueError(f"Partial transpose has trace {trace}")
    for count, value in list(values.items()):
        transposed = count[:2] + (count[3], count[2]) + count[4:]
        if values[transposed] != value:
            raise ValueError("Partial transpose failed the real transpose symmetry")
    reps = list(compositions(n, LOCAL))
    # The two trivial representations use |00> and the unnormalized vector
    # |11>+|22>. This normalization changes blocks only by positive congruence.
    lookup = {count: (i, 1) if values[count] else None for i, count in enumerate(reps)}
    vector = [values[count] for count in reps]
    block_count = 0
    failure_count = 0
    first_failure = None
    for name, size, entries in spin_rows(n, lookup):
        matrix = [[Fraction() for _ in range(size)] for _ in range(size)]
        for (i, j), form in zip(triangular_positions(size), entries):
            matrix[i][j] = matrix[j][i] = evaluate(form, vector)
        block_count += 1
        if not check_psd(matrix):
            failure_count += 1
            if first_failure is None:
                first_failure = {"sector": name, "matrix": [[str(x) for x in row] for row in matrix]}
    return {"ppt": failure_count == 0, "trace": str(trace), "nonzero_block_candidates": block_count,
            "non_psd_blocks": failure_count, "first_non_psd_block": first_failure}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    local_checks = verify_local_transform()
    control_lookup, _, control_vector = ghz_coordinates()
    control = check_ppt(3, control_lookup, control_vector)
    if not control["ppt"]:
        raise SystemExit("The exact GHZ witness failed the full-copy partial transpose")
    reps, lookup, _ = endpoint_coordinates()
    cert = json.loads(args.certificate.read_text())["endpoint"]["certificate"]
    if cert["type"] != "weights" or len(cert["weights"]) != len(reps):
        raise SystemExit("Expected the complete rational endpoint weights")
    vector = list(map(Fraction, cert["weights"]))
    _, rows, blocks = endpoint_model()
    if not verify(rows, blocks, vector)["verified"]:
        raise SystemExit("The input is not an exact original-PSD endpoint witness")
    endpoint = check_ppt(11, lookup, vector)
    report = {"local_transform_entries_checked": local_checks, "ghz": control, "endpoint": endpoint}
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
