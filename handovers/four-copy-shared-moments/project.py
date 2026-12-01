"""Determine which balanced observables can be eliminated from shared profile blocks."""

import argparse
import json
from pathlib import Path

from four_copy_pair_exchange import quotient
from four_copy_paired_swaps import build_model
from four_copy_projection_overlap import invariant_rank
from four_copy_shared_profile import shared_profile


PRIORITY = (4, 1, 2, 4)
PRIME = 2147483647


def selected_profiles(model):
    yield PRIORITY
    for profile in sorted(model.groups):
        if profile != PRIORITY and invariant_rank(profile) == 1:
            yield profile


def modular_full_rank(gram, pivots):
    matrix = [[value.numerator * pow(value.denominator, -1, PRIME) % PRIME
               for value in (gram[i][j] for j in pivots)] for i in pivots]
    for column in range(len(pivots)):
        pivot = next((i for i in range(column, len(pivots)) if matrix[i][column]), None)
        if pivot is None:
            return False
        matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
        inverse = pow(matrix[column][column], -1, PRIME)
        for i in range(column + 1, len(pivots)):
            multiplier = matrix[i][column] * inverse % PRIME
            for j in range(column + 1, len(pivots)):
                matrix[i][j] = (matrix[i][j] - multiplier * matrix[column][j]) % PRIME
    return True


def verify(block, pivots, dependencies):
    width = len(block.observables)
    remaining = set(range(width)) - set(pivots)
    if len(set(pivots)) != len(pivots) or remaining != dependencies.keys():
        raise ValueError("The Gram columns are not partitioned by pivots and dependencies")
    if not modular_full_rank(block.gram, pivots):
        raise ValueError("The modular Gram minor fails the independent lower-rank check")
    for j, coefficients in dependencies.items():
        if any(i >= j or i not in pivots for i in coefficients):
            raise ValueError("An affine dependence uses a nonpreceding pivot")
        for row in block.gram:
            if row[j] != sum(row[i] * value for i, value in coefficients.items()):
                raise ValueError("A dependence fails one of the original Gram rows")


def compute(model, profile):
    cells = tuple(model.cells[i] for i in model.groups[profile])
    block = shared_profile(profile, cells)
    pivots, dependencies = block.affine_elimination()
    verify(block, pivots, dependencies)
    return {
        "profile": profile,
        "invariant_rank": block.rank,
        "effect_columns": len(cells),
        "effect_span": sum(i < len(cells) for i in pivots),
        "additional_balanced_directions": sum(i >= len(cells) for i in pivots),
        "observables": block.observables,
        "pivots": pivots,
        "dependent_balanced_columns": {
            j: {i: str(value) for i, value in coefficients.items()}
            for j, coefficients in dependencies.items() if j >= len(cells)
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    model = quotient(build_model(11))
    if any(PRIME % i == 0 for i in range(2, 46341)):
        raise ValueError("The modulus must be prime")
    profiles = tuple(selected_profiles(model))
    print(json.dumps({"active_profiles": len(model.groups), "planned_profiles": profiles}), flush=True)
    with args.output.open("x") as stream:
        for profile in profiles:
            record = compute(model, profile)
            print(json.dumps(record, separators=(",", ":")), file=stream, flush=True)
            print(json.dumps({key: record[key] for key in ("profile", "effect_span",
                                                          "additional_balanced_directions")}), flush=True)


if __name__ == "__main__":
    main()
