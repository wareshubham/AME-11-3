"""Replay each archived direction on the original integer Gram and export its exact cut."""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

from four_copy_profile_effects import DENOMINATOR, conditioned_model, profile_blocks, read_weights


def verify(witness, report):
    pending = {tuple(row["profile"]): row for row in report["violations"]}
    if len(pending) != len(report["violations"]):
        raise ValueError("Duplicate violating profiles")
    if not pending:
        return []
    counts, *_ = conditioned_model()
    weights = read_weights(witness)
    cuts = []
    for profile, labels, raw, traces, rank in profile_blocks(counts):
        if profile not in pending:
            continue
        row = pending.pop(profile)
        direction = [Q(value) for value in row["direction"]]
        masses = [sum(weights.get(i, Q(0)) for i in orbit) for orbit in labels]
        mass = sum(masses)
        if mass <= 0 or len(direction) != len(masses) or not any(direction):
            raise ValueError("Invalid direction or profile mass")
        mean = sum(t*u for t,u in zip(traces, direction, strict=True)) / rank
        observed = sum(w*u for w,u in zip(masses, direction, strict=True)) / mass
        offset = observed - mean
        square = sum(direction[i]*direction[j]*entry
                     for i, line in enumerate(raw) for j, entry in enumerate(line)) / DENOMINATOR
        centered = (1-Q(1,rank)) * (square-mean**2*rank)
        form = centered-offset**2
        upper = Q(row["conditional_upper"])
        if (form >= 0 or form != Q(row["quadratic_form"]) or offset != Q(row["offset"])
                or centered != Q(row["centered_norm"]) or offset <= 0):
            raise ValueError("Direction replay differs from the original profile")
        if not 0 <= centered <= (upper-mean)**2 or upper < mean or observed <= upper:
            raise ValueError("The rational linear bound is invalid")
        peak = max(map(abs, direction))
        normalized = [(value-upper)/peak for value in direction]
        violation = sum(w*u for w,u in zip(masses, normalized, strict=True))
        if violation != mass*(observed-upper)/peak or violation <= 0:
            raise ValueError("Linear cut fails to separate the archived witness")
        cuts.append({"profile": profile, "rank": rank, "positive_profile_mass": str(mass),
                     "normalized_quadratic_form": str(form/peak**2),
                     "linear_cut_excess": str(violation), "rhs": "0",
                     "orbits": [{"counts": [counts[i][0] for i in orbit], "coefficient": str(value)}
                                for orbit, value in zip(labels, normalized, strict=True)]})
        if not pending:
            return cuts
    raise ValueError(f"Profile not found in pinned model: {list(pending)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("independent_report", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.witness, json.loads(args.independent_report.read_text())), indent=2))
