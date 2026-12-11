"""Lift the pinned-center reflection Grams through the sampled equations."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, islice
from math import isqrt
from pathlib import Path
import argparse
import json

EXP = Path(__file__).resolve().parents[1]


def load(path,name):
    spec = spec_from_file_location(name, EXP/path)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


previous = load("free-erasure-reflection-lift/run.py","reflection_lift")
core = load("free-erasure-common-equations/check.py","sampled_equations")
split = previous.search.split
raw = previous.verify.old.prior


def specifications(pins):
    cones = {}
    count = 0
    for z in sorted(set(pins)-{()}):
        for _,(a,e),(b,f) in split.splits(z):
            edge = z,*sorted((a,b))
            cones[edge] = max(cones.get(edge,0),e+f)
            count += 1
    return cones,count


def box(cones,pins,radii):
    lower = {}
    for (z,a,b),h in cones.items():
        target = pins[z]**2*3**h
        for k in (a,b):
            if k in pins:
                assert pins[k]>=0
            else:
                lower.setdefault(k,Q())
        if not target:
            continue
        if a in pins and b in pins:
            assert pins[a]*pins[b]>=target
        elif a in pins:
            assert pins[a]>0
            lower[b] = max(lower[b],target/pins[a])
        elif b in pins:
            assert pins[b]>0
            lower[a] = max(lower[a],target/pins[b])
        else:
            scaled = target*1024**2/(radii[a]*radii[b])
            root = isqrt(scaled.numerator//scaled.denominator)
            t = Q(root+(root*root<scaled),1024)
            lower[a] = max(lower[a],t*radii[a])
            lower[b] = max(lower[b],t*radii[b])
    return lower


def fit_box(rows,free,exp,cones,signs,pins,lower):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    indices = {k:i for i,k in enumerate(free)}
    steps = {k:Q(1,3**(exp[k]//2)) for k in free}
    bounds = []
    for k in free:
        radius = core.audit.rational_radius(exp[k],False)
        lo = lower.get(k,-radius)
        if lo>radius:
            return None,dict(status="empty sufficient box")
        bounds.append((lo/steps[k],radius/steps[k]))
    ri,ci,coeff,rhs = [],[],[],[]
    for i,row in enumerate(rows):
        offset = sum(a*pins[k] for k,a in row.items() if k in pins)
        terms = {k:a*steps[k] for k,a in row.items() if k not in pins}
        scale = max([abs(offset),*map(abs,terms.values())]) or Q(1)
        rhs.append(float(-offset/scale))
        for k,a in terms.items():
            ri.append(i);ci.append(indices[k]);coeff.append(float(a/scale))
    A = coo_matrix((coeff,(ri,ci)),shape=(len(rows),len(free))).tocsr()
    solver = linprog(np.zeros(len(free)),A_eq=A,b_eq=rhs,method="highs",
                     bounds=[(float(lo),float(hi)) for lo,hi in bounds],
                     options=dict(time_limit=45,primal_feasibility_tolerance=1e-10,
                                  dual_feasibility_tolerance=1e-10))
    report = dict(status=solver.message)
    if not solver.success:
        return None,report
    # There are no extra inequality rows. Recovery uses the active box faces.
    point,detail = split.recover_faces(rows,free,exp,cones,signs,pins,steps,
                                       lambda: (),solver,bounds)
    report["recovery"] = detail
    return point,report


def replay(values,keys,pins,generated,widths):
    assert all(values.get(k,0)==v for k,v in pins.items())
    assert all(values.get(k,0)**2*3**e<=1 for k,e in widths.items())
    assert all(sum(a*values.get(k,0) for k,a in r.items())==0 for r in generated)
    known = set(keys)|{()}
    count = 0
    for z in sorted(set(pins)-{()}):
        k,w = z
        universe = set(range(2*k))
        for size in range(max(1,2*k-6),min(6,2*k-1)+1):
            for rest in combinations(range(1,2*k),size-1):
                side = {0,*rest}
                a,e = raw.double(z,side)
                b,f = raw.double(z,universe-side)
                assert a in known and b in known
                x,y = values.get(a,0),values.get(b,0)
                assert x>=0 and y>=0 and x*y>=pins[z]**2*3**(e+f)
                count += 1
    return dict(sampled_rows=30000,nonempty_rows=len(generated),bounds=len(keys),
                split_grams=count,pins=len(pins)-1)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("widths")
    p.add_argument("report",type=Path)
    p.add_argument("witness",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    data = json.loads((EXP/"joint-erasure-ppt/result.json").read_text())["assignment"]
    pins = {():Q(1),**{(k,tuple(w)):Q(v) for (k,w),v in data}}
    assert len(pins)==124
    rows = [r for bg,b in islice(core.backgrounds(113006),30000) if (r:=core.relation(bg,b))]
    cones,count = specifications(pins)
    assert len(rows)==5940 and count==34435
    signs = {k for _,a,b in cones for k in (a,b)}
    keys = sorted((set(pins)|signs|{k for r in rows for k in r})-{()})
    exp = core.audit.read_widths(args.widths,keys)
    if args.verify:
        point = previous.read_values(args.witness,keys)
        assert replay(point,keys,pins,rows,exp)==json.loads(args.report.read_text())["replay"]
        print("exact common split certificate replayed",flush=True)
        return
    free = [k for k in keys if k not in pins]
    radii = {k:core.audit.rational_radius(exp[k],False) for k in free}
    lower = box(cones,pins,radii)
    report = dict(seed=113006,coordinates=len(keys),pinned=len(data),split_grams=count,
                  unique_grams=len(cones),diagonal_lower_bounds=len(lower),attempts=[])
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    point,info = fit_box(rows,free,exp,cones,signs,pins,lower)
    report["attempts"].append(dict(method="sufficient box",**info))
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    print(info,flush=True)
    if point is None:
        relevant = {edge:h for edge,h in cones.items() if not set(edge)<=pins.keys() and pins[edge[0]]}
        point,info = split.fit(rows,free,exp,relevant,signs,{k:v for k,v in pins.items() if k},
                               8,Q(),reduce=False,faces=True)
        report["attempts"].append(dict(method="sufficient polygon",info=info))
        args.report.write_text(json.dumps(report,indent=2)+"\n")
        print(info,flush=True)
    if point is not None:
        assert split.audit(point,signs,cones)==(0,0)
        report["replay"] = replay(point,keys,pins,rows,exp)
        report["exact_common_completion"] = True
        previous.search.lift.save(args.witness,keys,point)
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    print(report,flush=True)


if __name__ == "__main__":
    main()
