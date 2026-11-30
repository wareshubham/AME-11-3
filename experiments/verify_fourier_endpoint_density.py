"""Rebuild the exact LP rows and verify the shortening-count recurrence."""

import argparse
from fractions import Fraction as F
from functools import cache
import json
from math import comb
from pathlib import Path


N = 11


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


@cache
def polynomial(width, alphabet, weight):
    coefficients = [1]
    for factor in [-1]*weight + [alphabet-1]*(width-weight):
        coefficients = [a + factor*b for a, b in zip(coefficients+[0], [0]+coefficients, strict=True)]
    return tuple(coefficients)


def transpose_counts(counts, width, alphabet, divisor, spacing=1):
    return tuple(sum(F(polynomial(width, alphabet, spacing*w)[j], divisor)*a for w, a in enumerate(counts))
                 for j in range(width+1))


def checks(d, point):
    a = (F(1),) + (F(0),)*5 + tuple(point) + (3**d-1-sum(point),)
    b = transpose_counts(a, N, 9, 3**d)
    d_code = 3**(N-d)
    psi = [F(1, 3**min(t, N-t)) for t in range(N+1)]
    psi_counts = [comb(N, w) * sum((-1)**(w-t)*comb(w, t)*3**t*psi[t] for t in range(w+1))
                  for w in range(N+1)]
    q = [sum(F(choose(N-w, t-w), comb(N, t)*3**t)*a[w] for w in range(t+1)) for t in range(N+1)]
    out = {}
    for w in range(N+1):
        if w >= 6:
            out[f"a_nonnegative_{w}"] = a[w]
            out[f"a_ame_cap_{w}"] = psi_counts[w]-a[w]
            out[f"shortening_lower_{w}"] = 3**w*q[w]-3**max(0, d-2*(N-w))
            out[f"shortening_upper_{w}"] = 3**min(d, 2*w-N)-3**w*q[w]
        out[f"b_ame_floor_{w}"] = b[w]-psi_counts[w]
        overlap = [d_code*x-y for x, y in zip(q, psi, strict=True)]
        out[f"overlap_{w}"] = overlap[w]
        row = polynomial(N, 2, w)
        out[f"shadow_{w}"] = sum(l*x for l, x in zip(row, q, strict=True))
        out[f"cross_shadow_{w}"] = sum(l*x for l, x in zip(row, overlap, strict=True))
    for j, count in enumerate(transpose_counts(a, 4*N, 3, 3**d, spacing=3)):
        # The certificate row omits the positive denominator for this transform.
        out[f"ternary_dual_{j}"] = 3**d*count
    profiles = {
        1: (11, 11, 11, 3) + (0,)*8,
        3: (165, 165, 81, 25, 4) + (0,)*7,
        5: (462, 210, 84, 28, 7, 1) + (0,)*6,
    }
    for core, profile in profiles.items():
        out[f"error_family_{core}"] = comb(N, core)*d_code - sum(p*x for p, x in zip(profile, b, strict=True))
    return out


def rank_cap(n):
    return max(0, min(8, 2*n-11))


def shortening_bounds():
    caps = {(n, 0): 0 for n in range(12)}
    caps[6, 1] = 1
    for n in range(7, N+1):
        for r in range(1, rank_cap(n)+1):
            count_rank_one = n
            for omitted in range(1, n+1):
                if r-omitted > rank_cap(n-omitted):
                    count_rank_one = omitted-1
                    break
            if n-r == 5 and r >= 3:
                count_rank_one = min(count_rank_one, r+1)
            if r == 1:
                full = 0
            else:
                full = max(
                    (m*caps.get((n-1, r-1), 0)+(n-m)*caps.get((n-1, r-2), 0))//(n-6)
                    for m in range(count_rank_one+1)
                    if (m == 0 or r-1 <= rank_cap(n-1)) and (m == n or r-2 <= rank_cap(n-1))
                )
            ceiling = min(choose(n, 6), (3**r-1)//2, max(full, caps.get((n-1, r), 0)))
            caps[n, r] = ceiling
    return {str(n): [caps[n, r] for r in range(rank_cap(n)+1)] for n in range(6, N+1)}


def verify(report):
    if [record["rank"] for record in report["rank_results"]] != list(range(1, 9)):
        raise ValueError("Missing or repeated rank")
    best = 0
    for record in report["rank_results"]:
        d = record["rank"]
        dual = {key: F(value) for key, value in record["dual"].items()}
        if not dual or min(dual.values()) <= 0:
            raise ValueError("Expected positive dual weights")
        probes = [(F(0),)*5] + [tuple(F(i == j) for i in range(5)) for j in range(5)]
        dual_values = []
        independent_rows = []
        for probe in probes:
            data = checks(d, probe)
            independent_rows.append(data)
            dual_values.append(sum(factor*data[name] for name, factor in dual.items()))
        if record["rows"] != sum(
            any(row[name] != independent_rows[0][name] for row in independent_rows[1:])
            for name in independent_rows[0]
        ):
            raise ValueError("The independent row count disagrees")
        if record["status"] == "infeasible":
            if dual_values[0] >= 0 or len(set(dual_values)) != 1:
                raise ValueError("The Farkas certificate failed")
            continue
        upper = F(record["a6_upper"])
        point = tuple(map(F, record["primal"]))
        if record["status"] != "optimum" or point[0] != upper or min(checks(d, point).values()) < 0:
            raise ValueError("The primal is infeasible")
        if any(value != upper - probe[0] for value, probe in zip(dual_values, probes, strict=True)):
            raise ValueError("The exact dual is invalid")
        cap = upper//2
        if cap != record["weight_six_support_cap"]:
            raise ValueError("Incorrect integral support cap")
        best = max(cap, best)
    if best != report["weight_six_support_cap"]:
        raise ValueError("Incorrect global LP cap")
    caps = shortening_bounds()
    global_cap = max(caps[str(N)])
    if global_cap != 159:
        raise ValueError("Unexpected shortening bound")
    bad = comb(N, 6) - global_cap
    return {"verified": True, "weight_enumerator_lp_cap": best, "shortening_caps_by_size_and_rank": caps,
            "saturated_six_support_cap": global_cap, "minimum_nonsaturated_six_supports": bad,
            "minimum_noncommuting_unordered_pairs": bad}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(json.loads(args.report.read_text())), sort_keys=True))
