"""Audit and fit the shared Fourier matrices with joint erasure–PPT pins."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
FOUR = EXP/"four-copy-shared-boundary"


def load(path,name):
    spec = spec_from_file_location(name,path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


latest = load(EXP/"joint-ppt-two-site-positivity/run.py","latest_positivity")
fit = load(FOUR/"fit.py","fit_fourier")
raw = load(FOUR/"replay.py","raw_fourier")
width_audit = latest.earlier.projection


def evaluate(row,values):
    return sum(c*values[k] for k,c in row.items())


def projected(rows,known,width):
    equalities,inequalities = {},{}
    for row in rows:
        inside = {k:c for k,c in row.items() if k in known}
        if not (set(inside)-{()}):
            continue
        envelope = sum(abs(c)*width_audit.rational_radius(width[k])
                       for k,c in row.items() if k not in known)
        if not envelope:
            scale = inside[min(inside)]
            r = tuple(sorted((k,c/scale) for k,c in inside.items() if c))
            equalities[r] = dict(r)
            continue
        for sign in (1,-1):
            out = {k:sign*c for k,c in inside.items()}
            out[()] = out.get((),0)+envelope
            # Drop conditions implied by the same outward box.
            interval = out[()] - sum(abs(c)*width_audit.rational_radius(width[k])
                                      for k,c in out.items() if k)
            if interval>=0:
                continue
            scale = abs(out[min(k for k,c in out.items() if c)])
            r = tuple(sorted((k,c/scale) for k,c in out.items() if c))
            inequalities[r] = dict(r)
    return list(equalities.values()),list(inequalities.values())


def raw_replay(values):
    profiles = list(zip(*raw.PARTS))
    reps = Counter()
    groups = [[j for j,c in enumerate(profiles) if c==q] for q in dict.fromkeys(profiles)]
    for mask in range(2048):
        representative = sum(sum(1<<j for j in g[:sum(mask>>j&1 for j in g)]) for g in groups)
        reps[representative] += 1
    for m in reps:
        A = [[evaluate(raw.form(min(i,j),max(i,j),m),values) for j in range(5)] for i in range(5)]
        for size in range(1,6):
            for ix in combinations(range(5),size):
                assert raw.determinant([[A[i][j] for j in ix] for i in ix])>=0
    return dict(classes=len(reps),labeled_blocks=sum(reps.values()),principal_minors=31*len(reps))


def replay_dual(cert,side,pins,width,include_rows=True):
    claimed,factors,*linear = cert
    form = Counter()
    for m,R in factors:
        offset = 5-len(R)
        assert offset==m.bit_count()%2 and all(len(row)==len(R) for row in R)
        for i,j in combinations_with_replacement(range(offset,5),2):
            prod = sum(a*b for a,b in zip(R[i-offset],R[j-offset],strict=True))
            scale = prod*(1 if i==j else 2)*243**((i>0)+(j>0))
            if scale:
                for k,c in raw.form(i,j,m).items():
                    form[k] += scale*c
    if linear and include_rows:
        for i,value in linear[0]:
            q = Q(value)
            assert i<len(side[0]) or q>=0
            for k,c in (side[0]+side[1])[i].items():
                form[k] += q*c*10**20
    limit = sum(c*pins[k] if k in pins else abs(c)*width_audit.rational_radius(width[k])
                for k,c in form.items())/10**20
    if include_rows:
        assert limit==Q(claimed)<0
    return str(limit)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("result",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    pins = {():Q(1),**{(k,tuple(w)):Q(v) for (k,w),v in
                        json.loads((EXP/"joint-erasure-ppt/result.json").read_text())["assignment"]}}
    rows,*_,existing,_,_ = latest.problem(args,pins)
    incumbent = latest.earlier.read_values(EXP/"joint-ppt-two-site-positivity/assignment.json.gz",existing)
    incumbent = {k:incumbent.get(k,Q()) for k in [(),*existing]}
    model = fit.common.compile_model(fit.common.kernels(fit.common.SIZES))
    four = {k for symbols,_ in model.values() for k,_ in symbols if k}
    keys = sorted((four|pins.keys())-{()})
    allkeys = sorted(set(keys)|{k for row in rows for k in row if k})
    width = width_audit.read_widths(args.widths,allkeys)
    side = projected(rows,set(keys)|{()},width)
    if args.verify:
        result = json.loads(args.result.read_text())
        sides = side if result["projected_model"] else ([],[])
        if "assignment" in result:
            point = {():Q(1),**{(k,tuple(w)):Q(v) for (k,w),v in result["assignment"]}}
            assert all(point[k]==x for k,x in pins.items())
            assert all(point[k]**2*3**width[k]<=1 for k in keys)
            assert not any(evaluate(r,point) for r in sides[0])
            assert all(evaluate(r,point)>=0 for r in sides[1])
            assert raw_replay(point)==result["replay"]
        else:
            assert replay_dual(result["separator"],sides,pins,width)==result["verified_upper_bound"]
            if "fourier_only_upper_bound" in result:
                assert replay_dual(result["separator"],sides,pins,width,False)==result["fourier_only_upper_bound"]
        print("exact Fourier certificate replayed",flush=True)
        return
    counts,example = fit.common.assess(fit.common.entry_values(model,incumbent,set(existing)|{()}))
    if example:
        m, ix = example["mask"],example["indices"]
        mat = [[evaluate(raw.form(min(i,j),max(i,j),m),incumbent) for j in ix] for i in ix]
        assert not fit.common.psd(mat)
        example["independent_matrix"] = [list(map(str,row)) for row in mat]
    report = dict(fourier_coordinates=len(four),pins_in_fourier=len(four&pins.keys()),
                  incumbent=counts,first_failure=example,projected_rows=list(map(len,side)),
                  attempts=[])
    args.result.write_text(json.dumps(report,indent=2)+"\n")
    for sides in (side,None):
        info,values,cert = fit.solve(model,keys,width,{k:v for k,v in pins.items() if k},sides)
        use_side = sides is not None
        report["attempts"].append(dict(projected=use_side,**info))
        args.result.write_text(json.dumps(report,indent=2)+"\n")
        print(report["attempts"][-1],flush=True)
        if values is not None:
            assert all(values[k]==v for k,v in pins.items())
            assert all(values[k]**2*3**width[k]<=1 for k in keys)
            a,b = (sum(evaluate(r,values)!=0 for r in (sides or ([],[]))[0]),
                   sum(evaluate(r,values)<0 for r in (sides or ([],[]))[1]))
            report["attempts"][-1]["projected_failures"] = [a,b]
            if a or b:
                continue
            report.update(assignment=[[k,str(values[k])] for k in keys],
                          projected_model=use_side,replay=raw_replay(values))
            break
        if cert is not None:
            upper = replay_dual(cert,sides or ([],[]),pins,width)
            report.update(separator=cert,projected_model=use_side,verified_upper_bound=upper,
                          fourier_only_upper_bound=replay_dual(cert,sides or ([],[]),pins,width,False))
            break
    args.result.write_text(json.dumps(report,separators=(",",":"))+"\n")
    print({k:v for k,v in report.items() if k not in ("assignment","separator")},flush=True)


if __name__ == "__main__":
    main()
