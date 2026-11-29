"""Test the full three-copy PPT blocks with exact copy-factorization constraints."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from three_copy_factorization import equations
from three_copy_ppt_sdp import model, solve, verify


def factorized_model():
    representatives, (marginals, targets), blocks = model()
    factor_representatives, factor_rows, factor_targets, _ = equations()
    if representatives != factor_representatives:
        raise ValueError("The signed variable order differs between the models")
    width = len(representatives)
    dense = [[row.get(i, 0) for i in range(width)] for row in factor_rows]
    return representatives, (marginals + dense, targets + factor_targets), blocks


def verify_principal_minors(certificate, setup):
    from sympy import Matrix

    vector = list(map(Fraction, certificate["weights"]))
    _, _, blocks = setup
    checked = 0
    for name, size, data in blocks:
        values = [[0] * size for _ in range(size)]
        entry = 0
        for col in range(size):
            for row in range(col + 1):
                value = sum(coefficient * vector[i] for i, coefficient in data[entry].items())
                values[row][col] = values[col][row] = value
                entry += 1
        matrix = Matrix(values)
        for order in range(1, size + 1):
            for subset in combinations(range(size), order):
                if matrix.extract(subset, subset).det() < 0:
                    raise ValueError(f"Negative principal minor in block {name}: {subset}")
                checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--find", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--principal-minors", action="store_true",
                        help="also check every nonempty principal minor of each PSD block")
    args = parser.parse_args()
    setup = factorized_model()
    if args.verify is not None:
        certificate = json.loads(args.verify.read_text())
        result = verify(certificate, setup)
        if args.principal_minors:
            result["principal_minors"] = verify_principal_minors(certificate, setup)
    else:
        if args.principal_minors:
            parser.error("--principal-minors requires --verify")
        certificate, result = solve(setup)
        if certificate is not None:
            args.find.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps(result, sort_keys=True))
    return 0 if result.get("verified") else 1


if __name__ == "__main__":
    raise SystemExit(main())
