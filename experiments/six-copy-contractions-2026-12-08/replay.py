"""Independently solve the generated rows and substitute into every equation."""
import json
import sys
from fractions import Fraction
from itertools import islice
from pathlib import Path

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parents[1] / "handovers" / "six-copy-contractions"))
from search import backgrounds, relation


def solve(rows):
    basis = {}
    for original in rows:
        row = original.copy()
        constant = row.pop((), 0)
        while row:
            pivot = min(row)
            coefficient = row.pop(pivot)
            if pivot not in basis:
                basis[pivot] = (
                    {key: value / coefficient for key, value in row.items()},
                    constant / coefficient,
                )
                break
            tail, offset = basis[pivot]
            constant -= coefficient * offset
            for key, value in tail.items():
                row[key] = row.get(key, 0) - coefficient * value
                if row[key] == 0:
                    del row[key]
        else:
            if constant:
                raise ValueError("Nonzero residual in eliminated equation")
    assignment = {(): Fraction(1)}
    for pivot in sorted(basis, reverse=True):
        tail, offset = basis[pivot]
        assignment[pivot] = -offset - sum(
            coefficient * assignment.get(key, 0) for key, coefficient in tail.items()
        )
    return assignment, len(basis)


def main():
    baseline = json.loads((root / "result.json").read_text())
    rows = [
        relation(background, base)
        for background, base in islice(backgrounds(baseline["seed"]), baseline["rows"])
    ]
    solution, rank = solve(rows)
    for index, row in enumerate(rows):
        if sum(coefficient * solution.get(key, 0) for key, coefficient in row.items()):
            raise ValueError(f"Row {index} failed exact substitution")
    if rank != baseline["pivots"] or sum(map(bool, rows)) != baseline["nonzero"]:
        raise ValueError("Replay differs from the search report")
    print(json.dumps(dict(checked_rows=len(rows), rank=rank, nonzero_residuals=0,
                          constant=str(solution[()]), seed=baseline["seed"])))


if __name__ == "__main__":
    main()
