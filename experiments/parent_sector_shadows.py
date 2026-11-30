"""Recover an exact inverse-rank LP certificate for a parent-ground sector."""

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from math import comb
from pathlib import Path

from scipy.optimize import linprog

from parent_ground_gap import solve


N = 11
VARIABLES = 5
E = (0, 0, 0, 0, 0, 1)
ONE = (1, 0, 0, 0, 0, 0)
ZERO = (0,) * 6
UNIT = tuple(tuple(int(i == j) for i in range(6)) for j in range(6))
BENCHMARKS = (
    (F(1, 3), F(53, 200), F(139, 500), F(1221, 5000), F(1, 5)),
    (F(1, 3), F(2651, 10000), F(557, 2000), F(1223, 5000), F(1, 5)),
)


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def combine(weights, rows):
    return tuple(sum(a*b for a, b in zip(weights, column, strict=True))
                 for column in zip(*rows, strict=True))


def shadow(word, j):
    weights = [sum((-1)**k * comb(j, k) * choose(N-j, t-k) for k in range(min(t, j)+1))
               for t in range(N+1)]
    return combine(weights, word)


def weyl(word, w):
    weights = [(-1)**(w-t) * comb(w, t) * 3**t for t in range(w+1)]
    return combine(weights, word[:w+1])


def expressions():
    small = UNIT
    purity = small + small[::-1]
    cross = tuple(combine((F(243, 3**t), -1), (E, small[t])) for t in range(5)) + (ZERO,) * 7
    conditions = {}
    for t in range(1, 5):
        conditions[f"purity_lower_{t}"] = combine((1, -F(1, 3**t)), (small[t], ONE))
        conditions[f"purity_upper_{t}"] = combine((1, -1), (ONE, small[t]))
        conditions[f"rank_lower_{t}"] = combine((1, -F(1, 3**(5-t))), (small[t], E))
        conditions[f"partial_trace_{t}"] = combine((3**(5-t), -1), (E, small[t]))
    conditions["inverse_rank_lower"] = combine((1, -F(1, 121)), (E, ONE))
    conditions["inverse_rank_upper"] = combine((F(1, 2), -1), (ONE, E))
    for j in range(N+1):
        conditions[f"self_shadow_{j}"] = shadow(purity, j)
        conditions[f"cross_shadow_{j}"] = shadow(cross, j)
        conditions[f"self_weyl_{j}"] = weyl(purity, j)
        conditions[f"transition_weyl_{j}"] = weyl(cross[::-1], j)
    return {label: row for label, row in conditions.items() if any(row)}


def evaluate(row, values):
    return row[0] + sum(x*y for x, y in zip(row[1:], values, strict=True))


def exact_dual(labels, rows, support):
    target = (0, 0, 0, 0, -1)
    for indices in combinations(range(VARIABLES), len(support)):
        coefficients = [[rows[i][k+1] for i in support] for k in indices]
        solution = solve(coefficients, [target[k] for k in indices])
        if solution is None or any(value < 0 for value in solution):
            continue
        accumulated = combine(solution, [rows[i] for i in support])
        if accumulated[1:] == target:
            return {labels[i]: str(value) for i, value in zip(support, solution, strict=True) if value}, accumulated[0]
    raise ValueError("Could not recover the exact dual")


def optimum():
    conditions = expressions()
    labels, rows = tuple(conditions), tuple(conditions.values())
    scales = [max(map(abs, row)) for row in rows]
    result = linprog(
        list(-x for x in E[1:]),
        A_ub=[[float(-x / scale) for x in row[1:]] for row, scale in zip(rows, scales, strict=True)],
        b_ub=[float(row[0] / scale) for row, scale in zip(rows, scales, strict=True)],
        bounds=[(None, None)] * VARIABLES, method="highs",
    )
    if not result.success:
        raise ValueError(result.message)
    support = tuple(i for i, value in enumerate(result.ineqlin.marginals) if value < -1e-8)
    dual, upper = exact_dual(labels, rows, support)
    guess = tuple(F(float(x)).limit_denominator(10**6) for x in result.x)
    if guess[-1] == upper and all(evaluate(row, guess) >= 0 for row in rows):
        return dual, upper, guess
    closest = sorted(range(len(rows)), key=lambda i: (i not in support, abs(result.ineqlin.residual[i])))[:18]
    for indices in combinations(closest, VARIABLES):
        vertex = solve([rows[i][1:] for i in indices], [-rows[i][0] for i in indices])
        if vertex is not None and vertex[-1] == upper and all(evaluate(row, vertex) >= 0 for row in rows):
            return dual, upper, vertex
    raise ValueError("Could not recover the exact primal")


def check_benchmark(profile):
    p = 1/(243*profile[-1])
    alpha = (F(1), *profile)
    beta = tuple(((1-2*p)/3**t+p*p*u)/(1-p)**2 for t, u in enumerate(alpha))
    cross = tuple((F(1, 3**t)-p*u)/(1-p) for t, u in enumerate(alpha[:5])) + (F(0),)*7
    words = {"alpha": alpha+alpha[::-1], "beta": beta+beta[::-1], "cross": cross}
    checks = {label: evaluate(row, profile) for label, row in expressions().items()}
    for j in range(N+1):
        for label, word in words.items():
            checks[f"benchmark_{label}_shadow_{j}"] = shadow(tuple((u,) for u in word), j)[0]
        a, b, x = (weyl(tuple((u,) for u in words[label]), j)[0] for label in ("alpha", "beta", "cross"))
        checks[f"benchmark_alpha_weyl_{j}"] = a
        checks[f"benchmark_beta_weyl_{j}"] = b
        checks[f"benchmark_pair_gram_{j}"] = a*b-x*x
    return {"profile": [str(x) for x in profile], "checks": len(checks),
            "negative": {label: str(value) for label, value in checks.items() if value < 0}}


def run():
    dual, value, primal = optimum()
    return {"inverse_rank_bound": str(value), "dual": dual, "primal": [str(x) for x in primal],
            "rational_benchmarks": [check_benchmark(profile) for profile in BENCHMARKS]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    out = json.dumps(run(), sort_keys=True) + "\n"
    args.output.write_text(out)
    print(out, end="")
