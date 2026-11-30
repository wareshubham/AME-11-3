"""Replay the preceding rational law and check its reference dimensions directly."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import json
from math import comb
from pathlib import Path

from four_copy_harmonic import old_law
from four_copy_paired_swaps import build_model, multinomial


def verify(prior, recorded):
    sites = 11
    model = build_model(sites)
    law, _ = old_law(model, prior)
    by_shape = defaultdict(Counter)
    for (a, b, c, d, e, f, g, h, i), mass in law.items():
        shape = (a + b + e, c + i, d + h, f + g)
        reverse = (shape[0], shape[2], shape[1], shape[3])
        for r, counts in ((shape, (c, d, f)), (reverse, (d, c, f))):
            by_shape[r]["mass"] += mass / 2
            for j, count in enumerate(counts):
                by_shape[r][j] += mass * count / 2

    p = []
    for minus in range(sites + 1):
        p.append(sum(Fraction((-1)**l * comb(minus, l) * comb(sites - minus, r),
                              2**sites * 3**min(l + r, sites - l - r))
                     for l, r in product(range(minus + 1), range(sites - minus + 1))))
    raw_errors, orbit_errors = [], []
    raw_rows = orbit_rows = 0
    for shape in model.shapes:
        _, r, s, t = shape
        expected = multinomial(shape) * p[r + t] * p[s + t]
        if by_shape[shape]["mass"] != expected:
            raise ValueError(f"Exact shape mass mismatch at {shape}")
        differences = [
            by_shape[shape][j] - expected * count * ratio
            for j, (count, ratio) in enumerate(zip((r, s, t),
                                                   (Fraction(5, 6), Fraction(5, 6), Fraction(2, 3)),
                                                   strict=True))
        ]
        raw_rows += sum(bool(count) for count in (r, s, t))
        raw_errors.extend((*shape, j) for j, delta in enumerate(differences) if delta)
        if r <= s:
            if r == s:
                orbit = ((r, differences[0] + differences[1], (2, 3)),)
            else:
                orbit = ((r, differences[0], (2,)), (s, differences[1], (3,)))
            for count, delta, outcomes in (*orbit, (t, differences[2], (5,))):
                orbit_rows += bool(count)
                if delta:
                    orbit_errors.append([list(shape), list(outcomes)])

    if (orbit_rows != recorded["reference_rows"]
            or len(orbit_errors) != recorded["reference_violations_in_prior"]
            or orbit_errors[:5] != recorded["reference_violation_examples"]):
        raise ValueError("Independent audit disagrees with the run's reference rows")
    if (raw_rows, len(raw_errors)) != (210, 210):
        raise ValueError("Independent audit disagrees with expanded row counts")
    return {"exact": True, "prior_support": len(law), "raw_reference_rows": raw_rows,
            "raw_reference_violations": len(raw_errors), "orbit_reference_rows": orbit_rows,
            "orbit_reference_violations": len(orbit_errors)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior", type=Path)
    parser.add_argument("result", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.prior, json.loads(args.result.read_text())), indent=2))


if __name__ == "__main__":
    main()
