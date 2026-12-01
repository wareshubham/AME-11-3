"""Independently replay the coupled Haar rows before certifying the harmonic search."""

import argparse
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path

from four_copy_conditional_cauchy import cauchy_moment_bounds
from four_copy_conditional_moment import conditional_moment_bounds
from four_copy_outer_fourth import outer_fourth_aggregate_bounds
from four_copy_postselection import Row
from verify_four_copy_harmonic_lift import verify


CAP = Q(1, 729)


def second(k):
    return sum(Q(comb(k, j), 3**min(j, 11-j)) for j in range(k+1)) * Q(3, 4)**k


def reconstructed_rows(previous_report):
    directions = sorted({(r["sites"], Q(r["direction"][0]).limit_denominator(1024))
                         for stage in previous_report["rounds"]
                         for r in stage["supplementary_cauchy_directions"] if "direction" in r})
    by_size = {row.label[0]: row for row in conditional_moment_bounds(11, 5, CAP)
               if row.family == "conditional_moment_upper"}
    rows = list(cauchy_moment_bounds(11, 5, CAP))
    for k, direction in directions:
        increment = by_size[k]
        slope = Q(1, 2) + 2*direction
        limit = Q(11, 2) if slope >= 0 else Q(44, 5)
        previous = second(k-1)
        coeffs = {key: -slope*value/limit for key,value in increment.coefficients.items()}
        for key, value in increment.coefficients.items():
            if key[0] == k-1:
                coeffs[key] += value*direction**2
        rhs = direction**2*(1-2*previous) - 2*direction*(second(k)-previous)
        rows.append(Row("coupled_haar_direction", (k, direction.numerator, direction.denominator), coeffs, rhs))
    return rows, directions


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("result", type=Path)
    cli.add_argument("previous_report", type=Path)
    cli.add_argument("--outer-fourth", action="store_true")
    args = cli.parse_args()
    saved = json.loads(args.result.read_text())
    rows, directions = reconstructed_rows(json.loads(args.previous_report.read_text()))
    if args.outer_fourth:
        rows.extend(outer_fourth_aggregate_bounds())
    replay = verify(saved, active_haar=True, check_cauchy_moments=True, extra_bounds=rows,
                    check_outer_fourth=args.outer_fourth)
    replay["active_coupled_directions"] = [[k, str(t)] for k,t in directions]
    print(json.dumps(replay, indent=2))
