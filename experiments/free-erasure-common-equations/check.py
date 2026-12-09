"""Find or separate a shared rational completion of sampled six-copy rows."""
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
import argparse
import gzip
import json
from itertools import islice
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
ROOT = EXP.parent


def load_module(path, name):
    spec = spec_from_file_location(name, path)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


audit = load_module(EXP/"free-erasure-lift-audit/check.py", "row_projection")
order = load_module(EXP/"six-copy-order-bounds/check.py", "order_check")
from search import backgrounds, relation


def instance(executable):
    pins = audit.load(EXP/"free-erasure-grams/result.json")
    rows = []
    for number,(bg,base) in enumerate(islice(backgrounds(113006),30000),1):
        row = relation(bg,base)
        if row:
            rows.append((number,bg,base,row))
    keys = sorted({k for _,_,_,r in rows for k in r} | pins.keys() - {()})
    keys = [k for k in keys if k]
    exp = audit.read_widths(executable,keys)
    reduced = []
    for _,_,_,r in rows:
        new = {k:a for k,a in r.items() if k not in pins}
        offset = sum(a*pins[k] for k,a in r.items() if k in pins)
        if offset:
            new[()] = offset
        reduced.append(new)
    unknown = [k for k in keys if k not in pins]
    return pins, rows, keys, exp, reduced, unknown


def replay(pins, entries, keys, rows, exponents):
    values = {():Q(1)}
    old = -1
    for index,text in entries:
        assert type(index) is int and old < index < len(keys)
        old = index
        values[keys[index]] = Q(text)
    assert all(values.get(k,0) == x for k,x in pins.items())
    assert all(x*x*3**exponents[k] <= 1 for k,x in values.items() if k)
    for number,_,_,row in rows:
        assert not sum(a*values.get(k,0) for k,a in row.items()), number
    return len(values)-1


def check_dual(pins, rows, exponents, multipliers, independent=False):
    combo = Counter()
    for i,y in multipliers:
        _, bg, base, row = rows[i]
        if independent:
            assert audit.independent_row(bg,base) == row
        for k,a in row.items():
            combo[k] += y*a
    outside = {k:a for k,a in combo.items() if a and k not in pins}
    if independent:
        assert all(audit.independent_width(k) == exponents[k] for k in outside)
    offset = sum(a*pins[k] for k,a in combo.items() if k in pins)
    limit = sum(abs(a)*audit.rational_radius(exponents[k]) for k,a in outside.items())
    return abs(offset)-limit


def solve(pins, rows, exp, reduced, keys):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, eye, hstack

    n = len(keys)
    indices = {key:i for i,key in enumerate(keys)}
    steps = {k:Q(1,3**(exp[k]//2)) for k in keys}
    radius = [audit.rational_radius(exp[k],False)/steps[k] for k in keys]
    lhs, ri, ci, rhs, scales = [], [], [], [], []
    for i,row in enumerate(reduced):
        terms = {k:a*steps[k] for k,a in row.items() if k}
        target = -row.get((),0)
        factor = max([abs(target),*map(abs,terms.values())]) or Q(1)
        rhs.append(float(target/factor))
        scales.append(factor)
        for k,a in terms.items():
            ri.append(i)
            ci.append(indices[k])
            lhs.append(float(a/factor))
    count = len(rows)
    matrices = hstack([coo_matrix((lhs,(ri,ci)),shape=(count,n)),eye(count),-eye(count)]).tocsc()
    objective = np.r_[np.zeros(n), np.ones(2*count)]
    attempts = []
    for buffer in (Q(1,100),Q(0)):
        bounds = [(-float(v*(1-buffer)),float(v*(1-buffer))) for v in radius]
        fit = linprog(objective,A_eq=matrices,b_eq=rhs,bounds=bounds+[(0,None)]*(2*count),
                      method="highs",options={"time_limit":45,"primal_feasibility_tolerance":1e-9,
                                              "dual_feasibility_tolerance":1e-9})
        info = dict(buffer=str(buffer), status=fit.message)
        attempts.append(info)
        print(info,flush=True)
        if not fit.success:
            continue
        info["residual_objective"] = float(fit.fun)
        if fit.fun > 1e-8:
            y = [(i,Q(float(a)).limit_denominator(10**9)/s)
                 for i,(a,s) in enumerate(zip(fit.eqlin.marginals,scales)) if abs(a)>1e-10]
            gap = check_dual(pins,rows,exp,y)
            info["dual_support"] = len(y)
            info["exact_outward_gap"] = str(gap)
            if gap>0:
                assert check_dual(pins,rows,exp,y,independent=True) == gap
                proof = [[rows[i][0],str(v)] for i,v in y]
                return attempts,None,proof
            continue

        pivot,rank = order.solve(reduced)
        info["rank"] = rank
        info["recoveries"] = []
        for denominator in (10**10,10**15):
            free = {k:steps[k]*Q(round(float(x)*denominator),denominator)
                    for k,x in zip(keys,fit.x[:n]) if k not in pivot and x}
            point = {**order.repair(reduced,free),**pins}
            bad = sum(x*x*3**exp[k] > 1 for k,x in point.items() if k)
            info["recoveries"].append(dict(denominator=denominator,magnitude_failures=bad))
            if not bad:
                return attempts,point,None
    return attempts,None,None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("widths")
    parser.add_argument("report",type=Path)
    parser.add_argument("witness",type=Path)
    parser.add_argument("--verify",action="store_true")
    args = parser.parse_args()
    pins,rows,keys,exp,reduced,unknown = instance(args.widths)
    if args.verify:
        saved = json.loads(args.report.read_text())
        if saved.get("exact_completion"):
            entries = json.loads(gzip.decompress(args.witness.read_bytes()))
            assert replay(pins,entries,keys,rows,exp) == saved["nonzero"]
        else:
            indices = {number:i for i,(number,*_) in enumerate(rows)}
            multipliers = [(indices[n],Q(v)) for n,v in saved["separator"]]
            assert check_dual(pins,rows,exp,multipliers,independent=True) > 0
        print("exact certificate replayed",flush=True)
        return
    report = dict(seed=113006, sampled_rows=30000, nonempty_equations=len(rows),
                  coordinates=len(keys), pins=len(pins)-1)
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    attempts,point,separator = solve(pins,rows,exp,reduced,unknown)
    report["attempts"] = attempts
    if point is not None:
        entries = [[i,str(point[k])] for i,k in enumerate(keys) if point.get(k)]
        report["nonzero"] = replay(pins,entries,keys,rows,exp)
        report["exact_completion"] = True
        args.witness.write_bytes(gzip.compress(json.dumps(entries,separators=(",",":")).encode(),mtime=0))
    if separator is not None:
        report["separator"] = separator
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    print({k:v for k,v in report.items() if k!="separator"},flush=True)


if __name__ == "__main__":
    main()
