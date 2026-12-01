"""Necessary linear rows for directions in the adjacent Haar moment inequalities."""
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from four_copy_conditional_cauchy import cauchy_moment_bounds
from four_copy_conditional_moment import conditional_moment_bounds


def direction_row(n, order, cap, k, t):
    upper = next(row for row in conditional_moment_bounds(n, order, cap)
                 if row.label == (k,) and row.family.endswith("_upper"))
    def second(j):
        return Q(3,4)**j * sum(Q(comb(j,i),3**min(i,n-i)) for i in range(j+1))
    previous = second(k-1)
    delta = second(k) - previous
    slope = 2*t + Q(1,2)
    multiplier = slope / (Q(11,2) if slope >= 0 else Q(44,5))
    # -t² F_prev - multiplier*(F_k-F_prev) <= t²*(1-2v_prev)-2t*delta.
    coefficients = {key: (t*t-multiplier if key[0]==k-1 else -multiplier)*c
                    for key,c in upper.coefficients.items()}
    return upper._replace(family="coupled_haar_direction", label=(k,t.numerator,t.denominator),
                          coefficients=coefficients, rhs=t*t*(1-2*previous)-2*t*delta)


def additional_rows():
    audit = Path("experiments/four-copy-haar-active-2026-12-01/independent-verification.json")
    directions = sorted({(v["sites"],Q(v["direction"][0]).limit_denominator(1024))
                         for record in json.loads(audit.read_text())["rounds"]
                         for v in record["supplementary_cauchy_directions"] if "direction" in v})
    return [*cauchy_moment_bounds(11,5,Q(1,729)),
            *(direction_row(11,5,Q(1,729),k,t) for k,t in directions)]
