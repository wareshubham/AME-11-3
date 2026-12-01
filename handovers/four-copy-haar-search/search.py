"""Solve or replay the aggregate/lift model with active conditional Haar bounds."""
import argparse
import json
from fractions import Fraction
from pathlib import Path

from four_copy_conditional_moment import conditional_moment_bounds
from four_copy_harmonic_lift import (
    AggregateModel, AntisymmetricReferenceModel, build_model, quotient, run, test_model, verify,
)
from four_copy_outer_fourth import outer_fourth_aggregate_bounds


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--verify", type=Path)
    cli.add_argument("--coupled-haar", action="store_true")
    cli.add_argument("--outer-fourth", action="store_true")
    cli.add_argument("--coordinate-start", action="store_true")
    cli.add_argument("--method", choices=("highs-ds", "highs-ipm"), default="highs-ds")
    args = cli.parse_args()
    cap = Fraction(1, 729)
    base = build_model(11)
    detailed = AntisymmetricReferenceModel(quotient(base))
    aggregate = AggregateModel(detailed)
    eq, bounds, blocks = test_model(11, 5, cap, pair_exchange=True, flat=True)
    haar = list(conditional_moment_bounds(11, 5, cap))
    if len(haar) != 12 or {row.label for row in haar} != {(k,) for k in range(6, 12)}:
        raise ValueError("Incomplete conditional Haar constraints")
    bounds = [*bounds, *haar]
    if args.coupled_haar:
        from coupling import additional_rows
        bounds.extend(additional_rows())
    if args.outer_fourth:
        bounds.extend(outer_fourth_aggregate_bounds())
    if args.verify:
        report = json.loads(args.verify.read_text())
        print(verify(base, detailed, aggregate, eq, bounds, blocks, report))
        return
    prior = Path("experiments/four-copy-postselection-scaled-2026-11-30/result.json")
    run(base, detailed, aggregate, eq, bounds, blocks, prior, args.output, 125, 3,
        args.method, 1e-9, reference_spectral=True, projection_caps=True, aggregate_row_basis=True,
        coordinate_start=args.coordinate_start)


if __name__ == "__main__":
    main()
