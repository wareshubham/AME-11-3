"""Replay joint profile checks with an exact range test and rank-one criterion."""

import argparse
from fractions import Fraction as Q
import json
from math import comb, lcm
from pathlib import Path

from flint import fmpz_mat

from four_copy_conditional_moment import conditional_moment_bounds
from four_copy_pair_moments import sectors
from four_copy_profile_effects import DENOMINATOR, conditioned_model, profile_blocks, read_weights


def audit_haar(counts, weights):
    """Evaluate the scalar Haar bounds directly in the pinned label order."""
    if sectors()[0][:2] != (0, 0):
        raise ValueError("The first label is not the fully symmetric irrep")
    histogram = [Q(0)] * 12
    for cell, mass in weights.items():
        histogram[counts[cell][0][0]] += mass
    moments = {k: Q(81, 15)**k * sum(mass*comb(count, k) for count, mass in enumerate(histogram)
                                   if count >= k) / comb(11, k) for k in range(5, 12)}
    if moments[5] != 1:
        raise ValueError("The archived witness has the wrong five-site fourth moment")
    rows = list(conditional_moment_bounds(11, 5, Q(1, 729)))
    violations = []
    for row in rows:
        k, = row.label
        increment = moments[k] - moments[k-1]
        lhs = -increment if row.family == "conditional_moment_lower" else increment
        if lhs > row.rhs:
            violations.append({"family": row.family, "sites": k, "excess": str(lhs-row.rhs)})
    return {"checked_rows": len(rows), "six_site_fourth_moment": str(moments[6]),
            "violations": violations}


def check_profile(raw, traces, rank, probabilities, *, denominator=DENOMINATOR):
    size = len(probabilities)
    trace_numerators = [sum(row) for row in raw]
    if traces != [Q(value, denominator) for value in trace_numerators] or sum(traces) != rank:
        raise ValueError("Original integer Gram and reported traces differ")
    offsets = [probability - trace/rank for probability, trace in zip(probabilities, traces, strict=True)]
    if not any(offsets):
        return None
    scale = rank * denominator
    rhs = [scale * value for value in offsets]
    matrix = [[(rank-1) * (scale * value - trace_numerators[i]*trace_numerators[j])
               for j, value in enumerate(row)] for i, row in enumerate(raw)]
    common = lcm(*(value.denominator for value in rhs))
    augmented = [[*row, value.numerator * (common // value.denominator)]
                 for row, value in zip(matrix, rhs, strict=True)]
    reduced, denominator_scale, row_rank = fmpz_mat(augmented).rref()
    denominator_scale = int(denominator_scale)
    pivots = []
    start = 0
    for i in range(row_rank):
        pivot = next(j for j in range(start, size+1) if reduced[i,j])
        pivots.append(pivot)
        start = pivot + 1
    direction = [Q(0)] * size
    if pivots and pivots[-1] == size:
        # A null vector pairing with rhs rules out the rank-one subtraction.
        pivots.pop()
        for free in sorted(set(range(size)) - set(pivots)):
            direction = [Q(j == free) for j in range(size)]
            for i, pivot in enumerate(pivots):
                direction[pivot] = Q(-int(reduced[i,free]), denominator_scale)
            if sum(a*b for a,b in zip(direction, rhs, strict=True)):
                break
        else:
            raise ValueError("An inconsistent range test yielded no null direction")
    else:
        for i, pivot in enumerate(pivots):
            direction[pivot] = Q(int(reduced[i,size]), denominator_scale*common)
        # Exact solution of C x = w on the original integer-centered Gram.
        if any(sum(a*b for a,b in zip(row, direction, strict=True)) != value
               for row, value in zip(matrix, rhs, strict=True)):
            raise ValueError("Independent range solution fails the original matrix")
        if sum(a*b for a,b in zip(direction, rhs, strict=True)) <= 1:
            return None

    # Check the violating direction directly against the original unchanged data.
    raw_form = sum(direction[i]*direction[j]*entry for i,row in enumerate(raw)
                   for j,entry in enumerate(row) if direction[i] and direction[j])
    trace_form = sum(a*b for a,b in zip(direction, traces, strict=True))
    offset_form = sum(a*b for a,b in zip(direction, offsets, strict=True))
    centered_norm = (1-Q(1,rank))*(raw_form/denominator-trace_form**2/rank)
    defect = centered_norm - offset_form**2
    if defect >= 0:
        raise ValueError("Recovered direction does not violate the original inequality")
    if centered_norm < 0:
        raise ValueError("The original centered Gram produced a negative square")
    if offset_form < 0:
        direction = [-value for value in direction]
        offset_form, trace_form = -offset_form, -trace_form
    envelope = (offset_form + centered_norm/offset_form)/2 if centered_norm else Q(0)
    return {"direction": list(map(str, direction)), "quadratic_form": str(defect),
            "centered_norm": str(centered_norm), "offset": str(offset_form),
            "conditional_upper": str(trace_form/rank+envelope)}


def verify(witness, log):
    archived = [json.loads(line) for line in log.read_text().splitlines() if line.strip()]
    summary = archived.pop() if archived and archived[-1].get("complete") is True else None
    expected = {tuple(row["profile"]): row for row in archived}
    if len(expected) != len(archived):
        raise ValueError("Duplicate profile in the frozen log")
    weights = read_weights(witness)
    counts, *_ = conditioned_model()
    if sum(weights.values()) != 1 or any(mass < 0 for mass in weights.values()):
        raise ValueError("Invalid witness normalization or sign")
    seen, visited, failures = set(), set(), []
    skipped = 0
    for profile, labels, raw, traces, rank in profile_blocks(counts):
        if profile in visited:
            raise ValueError("Duplicate enumerated profile")
        visited.add(profile)
        indices = [i for cell in labels for i in cell]
        if len(set(indices)) != len(indices) or seen.intersection(indices):
            raise ValueError("Profile partition overlaps")
        seen.update(indices)
        masses = [sum((weights.get(i, Q(0)) for i in cell), Q(0)) for cell in labels]
        mass = sum(masses)
        if not mass:
            skipped += 1
            if profile in expected:
                raise ValueError("Frozen log includes a zero-mass profile")
            continue
        violation = check_profile(raw, traces, rank, [value/mass for value in masses])
        result = expected.pop(profile, None)
        if result is None and summary is not None:
            raise ValueError(f"Frozen log omits {profile}")
        if result is not None and (result["rank"] != rank or result["passed"] != (violation is None)):
            raise ValueError(f"Exact profile verdict differs at {profile}")
        if violation:
            failures.append({"profile": profile, **violation})
    if len(visited) != 340 or seen != set(range(len(counts))) or not set(weights) <= seen or expected:
        raise ValueError("The independent audit did not cover all profiles and cells")
    tested = len(visited) - skipped
    independent = {"complete": True, "tested": tested, "failed": len(failures), "zero_mass": skipped}
    if summary is not None and summary != independent:
        raise ValueError("The independent counts differ from the frozen summary")
    return {**independent, "verified_cells": len(seen), "frozen_profiles_compared": len(archived),
            "violations": failures, "supplementary_haar": audit_haar(counts, weights)}


def control():
    gram = [[1, 0], [0, 1]]
    traces = [Q(1), Q(1)]
    for p in ([Q(1), Q(0)], [Q(1, 2)]*2):
        assert check_profile(gram, traces, 2, p, denominator=1) is None
    assert check_profile(gram, traces, 2, [Q(2), Q(-1)], denominator=1) is not None
    assert check_profile([[1, 1], [1, 1]], [Q(1, 2)]*2, 1, [Q(1), Q(0)], denominator=4) is not None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("frozen_log", type=Path)
    args = parser.parse_args()
    control()
    print(json.dumps(verify(args.witness, args.frozen_log), indent=2))
