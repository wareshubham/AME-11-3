"""Bound the number of weight-six supports of an AME parity stabilizer group."""

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from math import comb
from pathlib import Path

from scipy.optimize import linprog

from parent_ground_gap import solve


N = 11
DIM = 5
ZERO = (0,) * (DIM + 1)
ONE = (1, 0, 0, 0, 0, 0)
TARGET = (-1, 0, 0, 0, 0)


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def combine(weights, forms):
    return tuple(sum(c*x for c, x in zip(weights, column, strict=True))
                 for column in zip(*forms, strict=True))


def krawtchouk(length, alphabet, j, w):
    return sum((-1)**m * (alphabet-1)**(j-m) * comb(w, m) * choose(length-w, j-m)
               for m in range(min(j, w)+1))


def weights(d):
    a = [ONE] + [ZERO]*5
    a.extend(tuple(int(i == j) for i in range(DIM + 1)) for j in range(1, DIM + 1))
    a.append((3**d-1, -1, -1, -1, -1, -1))
    return a


def pure_counts():
    spectrum = []
    for t in range(N+1):
        spectrum.append(3**max(0, 2*t-N)-sum(comb(t, j)*spectrum[j] for j in range(t)))
    return [comb(N, j)*q for j, q in enumerate(spectrum)]


def constraints(d):
    a = weights(d)
    b = [combine([F(krawtchouk(N, 9, j, w), 3**d) for w in range(N+1)], a)
         for j in range(N+1)]
    q = [combine([F(choose(t, w), comb(N, w) * 3**t) for w in range(N+1)], a)
         for t in range(N+1)]
    psi = [F(1, 3**min(t, N-t)) for t in range(N+1)]
    code_dimension = 3**(N-d)
    expected = pure_counts()
    rows = {}
    for w in range(6, N+1):
        rows[f"a_nonnegative_{w}"] = a[w]
        rows[f"a_ame_cap_{w}"] = combine((expected[w], -1), (ONE, a[w]))
    for w in range(N+1):
        rows[f"b_ame_floor_{w}"] = combine((1, -expected[w]), (b[w], ONE))
        rows[f"overlap_{w}"] = combine((code_dimension, -psi[w]), (q[w], ONE))
    for t in range(6, N+1):
        rows[f"shortening_lower_{t}"] = combine(
            (3**t, -3**max(0, d-2*(N-t))), (q[t], ONE))
        rows[f"shortening_upper_{t}"] = combine(
            (3**min(d, 2*t-N), -3**t), (ONE, q[t]))
    for j in range(N+1):
        factors = [krawtchouk(N, 2, t, j) for t in range(N+1)]
        shadow = combine(factors, q)
        pure_shadow = sum(x*y for x, y in zip(factors, psi, strict=True))
        rows[f"shadow_{j}"] = shadow
        rows[f"cross_shadow_{j}"] = combine((code_dimension, -pure_shadow), (shadow, ONE))
    for j in range(4*N+1):
        rows[f"ternary_dual_{j}"] = combine([krawtchouk(4*N, 3, j, 3*w) for w in range(N+1)], a)
    for core in (1, 3, 5):
        radius = (5-core)//2
        multipliers = [sum(choose(w, k)*choose(N-w, core-k)
                           for k in range(max(0, w-radius), min(w, core)+1))
                       for w in range(N+1)]
        rows[f"error_family_{core}"] = combine(
            (comb(N, core)*code_dimension, -1), (ONE, combine(multipliers, b)))
    for key in tuple(rows):
        row = rows[key]
        if not any(row[1:]):
            if row[0] < 0:
                raise ValueError(f"Contradictory constant row {key}")
            del rows[key]
    return rows


def value(form, point):
    return form[0] + sum(x*y for x, y in zip(form[1:], point, strict=True))


def reconstruct_dual(rows, support, target, use_normalization):
    face = [rows[i] for i in support]
    equations = list(zip(*(row[1:] for row in face), strict=True))
    if use_normalization:
        equations.append((1,) * len(face))
    for selected in combinations(range(len(equations)), len(face)):
        trial = solve([equations[i] for i in selected], [target[i] for i in selected])
        if trial is not None and min(trial) >= 0:
            if all(sum(a*b for a, b in zip(row, trial, strict=True)) == rhs
                   for row, rhs in zip(equations, target, strict=True)):
                return trial
    raise ValueError("Could not reconstruct an exact dual")


def optimize(d):
    instances = constraints(d)
    labels, rows = tuple(instances), tuple(instances.values())
    scales = [max(map(abs, row)) for row in rows]
    normalized = [[float(v / scale) for v in row] for row, scale in zip(rows, scales, strict=True)]
    result = linprog(TARGET, A_ub=[[-v for v in row[1:]] for row in normalized],
                     b_ub=[row[0] for row in normalized], bounds=[(None, None)]*DIM, method="highs")
    if result.status == 2:
        dual_fit = linprog([row[0] for row in normalized],
                           A_eq=list(zip(*(row[1:] + [1] for row in normalized), strict=True)),
                           b_eq=[0]*DIM + [1], bounds=(0, None), method="highs")
        if not dual_fit.success:
            raise ValueError("Could not locate a Farkas certificate")
        support = tuple(i for i, v in enumerate(dual_fit.x) if v > 1e-8)
        selected_scales = [scales[i] for i in support]
        normalized_exact = [combine((F(1, scale),), (row,)) for row, scale in zip(rows, scales, strict=True)]
        dual = reconstruct_dual(normalized_exact, support, (0,)*DIM+(1,), True)
        dual = [y/scale for y, scale in zip(dual, selected_scales, strict=True)]
        upper = combine(dual, [rows[i] for i in support])[0]
        if upper >= 0:
            raise ValueError("The exact Farkas certificate is inconclusive")
        return {"rank": d, "status": "infeasible", "rows": len(rows),
                "dual": {labels[i]: str(y) for i, y in zip(support, dual, strict=True) if y}}
    if not result.success:
        raise ValueError(result.message)

    support = tuple(i for i, v in enumerate(result.ineqlin.marginals) if v < -1e-8)
    dual = reconstruct_dual(rows, support, TARGET, False)
    upper = combine(dual, [rows[i] for i in support])[0]
    point = tuple(F(float(v)).limit_denominator(10**6) for v in result.x)
    if point[0] != upper or any(value(row, point) < 0 for row in rows):
        close = sorted(range(len(rows)), key=lambda i: (i not in support, abs(result.ineqlin.residual[i])))[:18]
        for indices in combinations(close, DIM):
            vertex = solve([rows[i][1:] for i in indices], [-rows[i][0] for i in indices])
            if vertex is not None and vertex[0] == upper and all(value(row, vertex) >= 0 for row in rows):
                point = vertex
                break
        else:
            raise ValueError("Could not reconstruct an exact primal")
    return {"rank": d, "status": "optimum", "rows": len(rows), "a6_upper": str(upper),
            "weight_six_support_cap": upper//2, "primal": [str(x) for x in point],
            "dual": {labels[i]: str(y) for i, y in zip(support, dual, strict=True) if y}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    results = [optimize(d) for d in range(1, 9)]
    report = {"rank_results": results, "weight_six_support_cap": max(
        (record["weight_six_support_cap"] for record in results if record["status"] == "optimum"), default=0)}
    text = json.dumps(report, sort_keys=True) + "\n"
    args.output.write_text(text)
    print(text, end="")
