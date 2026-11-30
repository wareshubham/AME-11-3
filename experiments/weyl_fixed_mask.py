"""Find and verify an exact signed Fourier certificate for the R05c lift mask."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

from three_logical_weyl import ROOT, pairing, projective_rays


def fourier_system():
    labels = [(0, 0, 0, 0), *projective_rays(4)]
    data = json.loads((ROOT / "certificates/capped_weyl_zero_patterns.json").read_text())
    weights = [Fraction(1), *map(Fraction, data["weight_cap"]["weights"])]
    if len(weights) != len(labels):
        raise ValueError("Incorrect two-qutrit weight count")
    support = [index for index, weight in enumerate(weights) if weight != 0]
    # The label pairing combines the two opposite characters to 2 or -1.
    matrix = [
        [
            1 + 9 * (i == 0),
            *[
                (2 if pairing(u, labels[j]) == 0 else -1) + 9 * (i == j)
                for j in support[1:]
            ],
        ]
        for i, u in enumerate(labels)
    ]
    return support, matrix


def solve(matrix):
    """Eliminate the signed equations and h(0)=1 over the rationals."""
    row_count = len(matrix)
    column_count = len(matrix[0])
    rows = [list(map(Fraction, row)) for row in matrix]
    rows.append([Fraction(1), *([Fraction(0)] * (column_count - 1))])
    operations = [
        [Fraction(int(i == j)) for j in range(row_count + 1)]
        for i in range(row_count + 1)
    ]
    pivots = []
    for column in range(column_count):
        start = len(pivots)
        pivot = next((r for r in range(start, len(rows)) if rows[r][column]), None)
        if pivot is None:
            continue
        rows[start], rows[pivot] = rows[pivot], rows[start]
        operations[start], operations[pivot] = operations[pivot], operations[start]
        scale = rows[start][column]
        rows[start] = [entry / scale for entry in rows[start]]
        operations[start] = [entry / scale for entry in operations[start]]
        for r, row in enumerate(rows):
            if r == start or not (factor := row[column]):
                continue
            rows[r] = [a - factor * b for a, b in zip(row, rows[start], strict=True)]
            operations[r] = [
                a - factor * b for a, b in zip(operations[r], operations[start], strict=True)
            ]
        pivots.append(column)

    for combination in operations[len(pivots):]:
        if combination[-1]:
            # Move the h(0)=1 row to the other side to get e_0 as a row sum.
            return {
                "status": "infeasible",
                "multipliers": [
                    [i, str(-weight / combination[-1])]
                    for i, weight in enumerate(combination[:-1]) if weight
                ],
            }
    signed_weights = [Fraction(0)] * column_count
    for r, column in enumerate(pivots):
        signed_weights[column] = operations[r][-1]
    return {"status": "feasible", "signed_weights": list(map(str, signed_weights))}


def verify(result, support, matrix):
    if result["support_labels"] != support or result["equations"] != len(matrix):
        raise ValueError("The recorded system does not match the input mask")
    if result["status"] == "infeasible":
        combined = [Fraction(0)] * len(support)
        indices = set()
        for i, weight in result["multipliers"]:
            if type(i) is not int or not 0 <= i < len(matrix) or i in indices:
                raise ValueError("Invalid certificate row index")
            indices.add(i)
            multiplier = Fraction(weight)
            combined = [
                a + multiplier * b for a, b in zip(combined, matrix[i], strict=True)
            ]
        if combined != [1, *([0] * (len(support) - 1))]:
            raise ValueError("The certificate does not reproduce the identity coordinate")
    elif result["status"] == "feasible":
        weights = list(map(Fraction, result["signed_weights"]))
        if len(weights) != len(support) or weights[0] != 1:
            raise ValueError("The signed weights do not have the required normalization")
        if any(sum(a * b for a, b in zip(row, weights, strict=True)) for row in matrix):
            raise ValueError("The signed weights violate the Fourier equations")
    else:
        raise ValueError("Unexpected certificate status")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    support, matrix = fourier_system()
    if args.verify:
        result = json.loads(args.output.read_text())
    else:
        result = {"support_labels": support, "equations": len(matrix), **solve(matrix)}
    verify(result, support, matrix)
    if not args.verify:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "equations": len(matrix), "coordinates": len(support)}))


if __name__ == "__main__":
    main()
