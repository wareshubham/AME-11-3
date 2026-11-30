"""Test local Bell-sector Choi bounds and cross-order Fourier compression."""

import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from math import comb, gcd, isqrt, lcm
from pathlib import Path

from three_copy_fine_budget import N, model
from three_copy_fourier_choi import (
    attach, gram_model, projection_spectrum, spectral_intervals,
)
from three_copy_high_trivial import LinearUpper, capped_squares, moment_values, recover, search, violation_report
from three_copy_swap_compression import augment, identities


def purity(n, j):
    return Fraction(1, 3**min(j, n-j))


def bell_masses(n, k, j):
    """Trace on one fixed labeled Bell sector with h maximally entangled sites."""
    t = n-k
    masses = [
        sum((-1)**u * comb(t-h,u) * purity(n,j+h+u) / 3**(h+u)
            for u in range(t-h+1))
        for h in range(t+1)
    ]
    if min(masses) < 0 or sum(comb(t,h)*m for h,m in enumerate(masses)) != purity(n,j):
        raise ValueError("Invalid local Bell trace data")
    return masses


def sqrt_upper(value, bits=80):
    scale = 1 << bits
    numerator = isqrt((value.numerator * scale**2) // value.denominator)
    if Fraction(numerator**2, scale**2) < value:
        numerator += 1
    return Fraction(numerator, scale)


def rank_lower(trace, rank):
    if not rank:
        if trace:
            raise ValueError("A vanishing block has positive trace")
        return Fraction(0)
    return trace**2 / rank


def belldata(n, k, j):
    left = bell_masses(n,k,j)
    right = bell_masses(n,k,k-j)
    _, a, ra = projection_spectrum(n,k,j)
    _, b, rb = projection_spectrum(n,k,k-j)
    if left[-1] != a or right[-1] != b:
        raise ValueError("Global Bell-sector mass differs from the known eigenvalue")
    return left, right, a, b, ra, rb


def local_intervals(n, k, j):
    left, right, a, b, ra, rb = belldata(n,k,j)
    t = n-k
    old = spectral_intervals(n,k,j)
    single = [Fraction(0), Fraction(0)]
    combined = [Fraction(0), Fraction(0)]
    cross_upper = a*b
    for h, (x,y) in enumerate(zip(left,right,strict=True)):
        count = comb(t,h)
        dimension = 8**(t-h)
        removed = int(h < t)
        single[0] += count * rank_lower(x,min(dimension,ra-removed))
        single[1] += count * rank_lower(y,min(dimension,rb-removed))
        rank = min(dimension,ra+rb-2*removed)
        for i, sign in enumerate((1,-1)):
            combined[i] += count * rank_lower(x+sign*y,rank)/4
        if h < t:
            cross_upper += count * sqrt_upper(a*b*x*y)
    total = max(old["total"][0], *single), old["total"][1]
    overlap = old["overlap"][0], min(old["overlap"][1],cross_upper)
    even = (max(old["even"][0],combined[0],(total[0]+overlap[0])/2),
            min(old["even"][1],(total[1]+overlap[1])/2))
    odd = (max(old["odd"][0],combined[1],(total[0]-overlap[1])/2),
           min(old["odd"][1],(total[1]-overlap[0])/2))
    bounds = {"total":total,"overlap":overlap,"even":even,"odd":odd}
    if any(lo > hi for lo,hi in bounds.values()):
        raise ValueError("Inconsistent local Bell bounds")
    return bounds


def complement_energy_upper(mass_out, mass_in, cap, rank_out, rank_in):
    lo_out = rank_lower(mass_out,rank_out)
    if not rank_in or not rank_out:
        return capped_squares(mass_out,cap)
    lo_in = rank_lower(mass_in,rank_in)
    return min(2*cap*mass_out-lo_out,
               capped_squares(mass_out,cap)+2*min(mass_out*mass_in,cap*mass_in-lo_in))


def cross_intervals(n, k, j):
    """Bounds on energy left after removing a single local Bell compression."""
    left, right, a, b, ra, rb = belldata(n,k,j)
    t = n-k
    if t < 1:
        raise ValueError("The complement has no site to compress")
    lo = [Fraction(0)] * 3
    out_a = out_b = Fraction(0)
    for h in range(t):
        count = comb(t-1,h)  # The selected site lies outside the Bell mask.
        da = 8**(t-h)
        x,y = left[h],right[h]
        lo[0] += count*rank_lower(x,min(da,ra-1))
        lo[1] += count*rank_lower(x+y,min(da,ra+rb-2))/4
        lo[2] += count*rank_lower(x-y,min(da,ra+rb-2))/4
        out_a += count*x
        out_b += count*y
    outside = 8*9**(t-1)
    inside_residual = 9**(t-1)-1
    hi_a = complement_energy_upper(out_a,sum(comb(t,h)*left[h] for h in range(t+1))-a-out_a,
                                   a,min(outside,ra-1),min(inside_residual,ra-1))
    hi_b = complement_energy_upper(out_b,sum(comb(t,h)*right[h] for h in range(t+1))-b-out_b,
                                   b,min(outside,rb-1),min(inside_residual,rb-1))
    hi_parity = (hi_a+hi_b+2*sqrt_upper(hi_a*hi_b))/4
    return {"total":(lo[0],hi_a),"even":(lo[1],hi_parity),"odd":(lo[2],hi_parity)}


def aggregated(n, k, endpoint):
    result = defaultdict(lambda: [Fraction(0),Fraction(0)])
    for j in range(k+1):
        for name,(lo,hi) in endpoint(n,k,j).items():
            result[name][0] += comb(k,j)*lo
            result[name][1] += comb(k,j)*hi
    return dict(result)


def statistic(k, a, name):
    coefficient = Fraction(6**k * 2**(k-a), comb(N,k))
    if name == "overlap":
        return coefficient * (-1)**a
    if name == "marked":
        return coefficient * (-1)**a * Fraction(k-2*a,k)
    if (name == "even" and a%2) or (name == "odd" and not a%2):
        return Fraction(0)
    return coefficient


def augment_bell(rows, column):
    source = {(row.ss+row.aa,row.aa):i for i,row in enumerate(rows)
              if not isinstance(row,LinearUpper) and row.swap_shape is None}
    added = []
    by_source = defaultdict(list)
    limits = {"local":{},"cross":{}}
    for k in range(6,N+1):
        original = aggregated(N,k,spectral_intervals)
        for family, endpoint in (("local",local_intervals),("cross",cross_intervals)):
            if family == "cross" and k == N:
                continue
            interval = aggregated(N,k,endpoint)
            limits[family][str(k)] = {name:list(map(str,bounds)) for name,bounds in interval.items()}
            for name, (lo,hi) in interval.items():
                terms = {source[k,a]:statistic(k,a,name) for a in range(k+1)}
                if family == "cross":
                    for a in range(k+2):
                        if name == "total":
                            extra = statistic(k+1,a,"total")/18
                        else:
                            sign = 1 if name == "even" else -1
                            extra = (statistic(k+1,a,"total")+sign*statistic(k+1,a,"marked"))/36
                        terms[source[k+1,a]] = -extra
                common = lcm(*(coefficient.denominator for coefficient in terms.values()))
                ints = {i:int(v*common) for i,v in terms.items() if v}
                div = gcd(*ints.values())
                if not div or lo > hi:
                    raise ValueError("Degenerate Bell row")
                for side_index, (sign, bound) in enumerate(((-1,lo),(1,hi))):
                    if family == "local" and bound == original[name][side_index]:
                        continue
                    position = len(rows)+len(added)
                    side = "lower" if sign < 0 else "upper"
                    added.append(LinearUpper("bell_"+family,(k,name,side),sign*bound*common/div))
                    for i, value in ints.items():
                        by_source[i].append((position,sign*(value//div)))

    def new_column(count):
        sums = defaultdict(int)
        for i, coefficient in column(count):
            yield i, coefficient
            for position, factor in by_source.get(i,()):
                sums[position] += coefficient*factor
        for position, value in sums.items():
            if value:
                yield position,value

    return rows+added,new_column,limits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("previous_law", type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=float, default=155)
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")

    data = augment(model(args.witness))
    base_rows, base_column = attach(*gram_model(data))
    previous = json.loads(args.previous_law.read_text())["certificate"]
    weights, values = recover(previous, data, base_rows, base_column)
    if violation_report(base_rows,values)["total"]:
        raise ValueError("The preceding certificate fails its recorded constraints")
    rows,column,intervals = augment_bell(base_rows,base_column)
    audit = violation_report(rows,moment_values(weights,rows,column))
    summary = {
        "witness_sha256": sha256(args.witness.read_bytes()).hexdigest(),
        "previous_law_sha256": sha256(args.previous_law.read_bytes()).hexdigest(),
        "bell_rows": len(rows)-len(base_rows),
        "intervals": intervals,
        "previous_law_audit": audit,
    }
    if args.verify:
        saved = json.loads(args.verify.read_text())
        summary = json.loads(json.dumps(summary))
        if any(saved[key] != value for key,value in summary.items()):
            raise ValueError("The recorded Bell audit did not replay")
        if saved["status"] == "exact_feasible":
            checked, values = recover(saved["certificate"],data,rows,column)
            checks = identities(checked)
            if (violation_report(rows,values)["total"] or checks["forbidden_cells_with_positive_mass"]
                    or checks["antipodal_equalities_violated"]):
                raise ValueError("The recovered law violates a required interval or equality")
        elif saved["status"] != "inconclusive":
            raise ValueError("Unexpected recorded result")
        print(json.dumps({**summary,"status":saved["status"],"verified":True},sort_keys=True))
        return

    print(json.dumps(summary,sort_keys=True),flush=True)
    if audit["total"]:
        certificate,report = search(data,rows,column,args.seconds,condition_columns=True,solver_tolerance=1e-7)
    else:
        certificate,report = previous,{"status":"exact_feasible","reused_previous_law":True}
    saved = {**summary,"status":"inconclusive",**report,"certificate":certificate}
    args.output.write_text(json.dumps(saved,indent=2,sort_keys=True)+"\n")
    print(json.dumps({k:v for k,v in saved.items() if k != "certificate"},sort_keys=True))


if __name__ == "__main__":
    main()
