"""Verify the sector rank certificate using only exact standard-library arithmetic."""

import argparse
from collections import Counter
from fractions import Fraction as F
from math import comb
import json
from pathlib import Path


def shadows(word):
    answers = []
    for j in range(12):
        sums = Counter()
        for subset in range(1 << 11):
            sign = -1 if (subset & ((1 << j) - 1)).bit_count() % 2 else 1
            sums[subset.bit_count()] += sign
        answers.append(sum(sums[t] * word[t] for t in range(12)))
    return answers


def paulis(word):
    totals = []
    for t, value in enumerate(word):
        # Sum over exact supports to get 3^t times the t-site overlap.
        totals.append(3**t * value - sum(comb(t, j)*totals[j] for j in range(t)))
    return totals


def base_checks(values):
    rank_inverse = values[-1]
    small = (F(1), *values)
    alpha = small + small[::-1]
    scaled_cross = tuple(243*rank_inverse/3**t - small[t] for t in range(5)) + (F(0),)*7
    bounds = {"inverse_rank_lower": rank_inverse - F(1, 121),
              "inverse_rank_upper": F(1, 2) - rank_inverse}
    for t in range(1, 5):
        bounds.update({f"purity_lower_{t}": small[t] - F(1, 3**t),
                       f"purity_upper_{t}": 1 - small[t],
                       f"rank_lower_{t}": small[t] - rank_inverse/3**(5-t),
                       f"partial_trace_{t}": 3**(5-t)*rank_inverse - small[t]})
    for label, result in (
        ("self_shadow", shadows(alpha)), ("cross_shadow", shadows(scaled_cross)),
        ("self_weyl", paulis(alpha)), ("transition_weyl", paulis(scaled_cross[::-1])),
    ):
        bounds.update({f"{label}_{i}": entry for i, entry in enumerate(result)})
    return bounds


def benchmark(values, active):
    e = values[-1]
    p = 1/(243*e)
    short = (F(1), *values)
    complement = tuple(((1-2*p)*F(1, 3**t)+p*p*u)/(1-p)**2 for t, u in enumerate(short))
    overlap = tuple((F(1, 3**t)-p*u)/(1-p) for t, u in enumerate(short[:5])) + (F(0),)*7
    words = (short+short[::-1], complement+complement[::-1], overlap)
    original = base_checks(values)
    checks = {name: original[name] for name in active}
    for label, word in zip(("alpha", "beta", "cross"), words, strict=True):
        checks.update({f"benchmark_{label}_shadow_{j}": entry for j, entry in enumerate(shadows(word))})
    for j, (a, b, x) in enumerate(zip(*(paulis(word) for word in words), strict=True)):
        checks.update({f"benchmark_alpha_weyl_{j}": a, f"benchmark_beta_weyl_{j}": b,
                       f"benchmark_pair_gram_{j}": a*b-x*x})
    return len(checks), {name: str(x) for name, x in checks.items() if x < 0}


def verify(report):
    dual = {label: F(value) for label, value in report["dual"].items()}
    upper = F(report["inverse_rank_bound"])
    if not dual or min(dual.values()) <= 0:
        raise ValueError("Invalid dual weights")
    affine_tests = [(F(0),)*5] + [tuple(F(i == j) for j in range(5)) for i in range(5)]
    active = set()
    for point in affine_tests:
        row = base_checks(point)
        active.update(name for name, value in row.items() if value)
        if sum(multiplier * row[label] for label, multiplier in dual.items()) != upper - point[-1]:
            raise ValueError("The exact affine dual identity failed")
        shadow_identity = (135*row["self_shadow_4"] + 345*row["self_shadow_8"]
                           + 76*row["self_shadow_10"])/2 + 260*row["cross_shadow_9"]
        if shadow_identity != 8*(37 - 23*point[0] - 144*point[-1]):
            raise ValueError("The one-site purity dual identity failed")
    primal = tuple(map(F, report["primal"]))
    if primal[-1] != upper or min(base_checks(primal).values()) < 0:
        raise ValueError("The linear optimum has no matching exact primal")
    for record in report["rational_benchmarks"]:
        count, negative = benchmark(tuple(map(F, record["profile"])), active)
        if count != record["checks"] or negative != record["negative"]:
            raise ValueError("The rational benchmark tests disagree")
    rank_lower = -(-upper.denominator // upper.numerator)
    if rank_lower != 6:
        raise ValueError("Unexpected sector rank bound")
    polynomial = [F(-1, 14)*comb(x, 3) + F(2, 7)*comb(x, 4) - F(13, 42)*comb(x, 5)
                  for x in range(12)]
    if any(value > int(x >= 5) for x, value in enumerate(polynomial)):
        raise ValueError("The all-hit probability polynomial fails")
    product_mass = sum(comb(11, x)*F(1, 3)**x*F(2, 3)**(11-x)*value
                       for x, value in enumerate(polynomial))
    if product_mass != F(473, 3402):
        raise ValueError("The product-support probability bound failed")
    if any(F(comb(11-k, 5), 462) < F(19-5*k, 33) for k in range(12)):
        raise ValueError("The impurity secant line fails")
    threshold = F(9, 35)
    impurity = (26 - 12*threshold)/7
    mid_case = min(13*x - 14*x*x + F(6, 7) for x in (threshold, F(1, 2)))
    rank_six = 11*(1-(37-F(144, 6))/23)
    if min(mid_case, F(7, 2), rank_six) <= impurity:
        raise ValueError("A remaining impurity case does not imply the threshold")
    gap = F(36) / (66 + 3*impurity)
    return {"verified": True, "exact_lp_rows": len(active), "inverse_rank_bound": str(upper),
            "minimum_sector_rank": rank_lower, "ground_dimension_cap": 243 // rank_lower,
            "common_product_support_rank": -(-(243*product_mass).numerator // (243*product_mass).denominator),
            "impurity_threshold": str(impurity), "gap_threshold": str(gap)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(json.loads(args.report.read_text())), sort_keys=True))
