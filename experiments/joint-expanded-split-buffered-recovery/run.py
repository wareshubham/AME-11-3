"""Recover the expanded lift from a buffered floating-point proposal."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import chain
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("expanded", EXP / "joint-fourier-expanded-split-lift/run.py")
old = module_from_spec(spec)
spec.loader.exec_module(old)
split, search, earlier = old.split, old.search, old.earlier


def propose(rows, sampled, signs, keys, powers, pins, floors):
    free = sorted(set(keys) - pins.keys())
    steps = {k: Q(1,3**(powers[k]//2)) for k in free}
    positions = {k: i for i,k in enumerate(free)}
    radius = {k: earlier.projection.rational_radius(powers[k],False) for k in free}
    bounds = {k: (floors.get(k, Q(0) if k in signs else -radius[k])/steps[k],
                  radius[k]/steps[k]) for k in free}

    def matrix(lines, buffered):
        row_indices, columns, entries, rhs = [], [], [], []
        for form, constant in lines:
            constant += sum(c*pins[k] for k,c in form.items() if k in pins)
            terms = [(positions[k],c*steps[k]) for k,c in form.items() if k not in pins and c]
            if not terms:
                assert constant <= 0 if buffered else constant == 0
                continue
            scale = max(abs(constant),*(abs(c) for _,c in terms))
            if buffered and constant:
                terms.append((len(free),scale))
            row_indices.extend([len(rhs)]*len(terms))
            columns.extend(j for j,_ in terms)
            entries.extend(float(c/scale) for _,c in terms)
            rhs.append(float(-constant/scale))
        return coo_matrix((entries,(row_indices,columns)),
                          shape=(len(rhs),len(free)+1)).tocsr(),rhs

    eq, rhs = matrix(((row,Q(0)) for row in rows),False)
    variable_cones = {edge:h for edge,h in sampled.items() if not set(edge)<=pins.keys()}
    positive_floors = (({k:Q(-1)},v) for k,v in floors.items() if v>0)
    inequalities = chain(search.previous_conditions(variable_cones,powers,pins,steps),
                         positive_floors)
    ub, caps = matrix(inequalities,True)
    objective = np.zeros(len(free)+1)
    objective[-1] = -1
    result = linprog(objective,A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=caps,
                     bounds=[tuple(map(float,bounds[k])) for k in free]+[(0,1e-5)],
                     method="highs", options=dict(time_limit=45,
                         primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10))
    return result,free,steps,bounds


def recover(rows, cones, signs, powers, pins, result, free, steps, bounds):
    order = split.ref.order
    tests = []
    for tolerance, denominator in ((1e-9,10**15),(1e-11,10**16),(0,10**17)):
        fixed = pins.copy()
        rounded = {}
        for k,x in zip(free,result.x):
            lo,hi = bounds[k]
            if abs(x-float(lo)) <= tolerance:
                fixed[k] = lo*steps[k]
            elif abs(x-float(hi)) <= tolerance:
                fixed[k] = hi*steps[k]
            else:
                rounded[k] = min(hi,max(lo,Q(round(x*denominator),denominator)))*steps[k]
        reduced = []
        for row in rows:
            r = {k:c for k,c in row.items() if k not in fixed}
            constant = sum(c*fixed[k] for k,c in row.items() if k in fixed)
            if constant:
                r[()] = constant
            if r:
                reduced.append(r)
        info = dict(tolerance=tolerance,denominator=denominator,fixed=len(fixed))
        tests.append(info)
        try:
            pivots,_ = order.solve(reduced)
            values = order.repair(reduced,{k:v for k,v in rounded.items() if k not in pivots}) | fixed
        except ValueError:
            info["status"] = "inconsistent frozen bounds"
            continue
        neg, det = split.audit(values,signs,cones)
        info.update(negative_diagonals=neg,failed_determinants=det,
                    width_failures=sum(x>1 for x in order.ratios(values,powers).values()),
                    equation_failures=order.residuals(rows,values))
        if not (neg or det or info["width_failures"] or info["equation_failures"]):
            return values,tests
    return None,tests


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("report",type=Path)
    p.add_argument("witness",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    archive = json.loads((EXP / "joint-fourier-all-supported-splits/result.json").read_text())
    pins = {():Q(1), **{(k,tuple(w)):Q(v) for (k,w),v in archive["assignment"]}}
    rows,base,_,closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP / "six-copy-order-bounds/assignment.json.gz",base)
    prior = split.ref.load_assignment(EXP / "six-copy-reflection/assignment.json.gz",base)
    blocks,_,_ = split.collect(base,original,prior)
    sampled,signs = split.full_model(blocks,closures)
    expanded,count = old.box_fit.specifications(pins)
    assert count == 126422
    signs |= {k for _,a,b in expanded for k in (a,b)}
    keys = sorted((set(base)|set(pins)|signs)-{()})
    powers = earlier.projection.read_widths(args.widths,keys)

    def replay(point):
        result = old.full.independent(point,keys,pins,args.widths,False)
        check = old.box_fit.replay(point,keys,pins,rows,powers)
        assert check["split_grams"] == count
        return dict(result,shared_center_splits=count)

    if args.verify:
        report = json.loads(args.report.read_text())
        assert replay(earlier.read_values(args.witness,keys)) == report["replay"]
        print("Exact buffered expanded split witness replayed",flush=True)
        return

    report = dict(seed=113006,coordinates=len(keys),pins=len(pins)-1)
    def save():
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    save()
    inward = {k:earlier.projection.rational_radius(powers[k],False) for k in keys if k not in pins}
    floors = old.box_fit.box(expanded,pins,inward)
    result,free,steps,bounds = propose(rows,sampled,signs,keys,powers,pins,floors)
    report["solver"] = result.message
    if result.success:
        report["buffer"] = float(result.x[-1])
        save()
        cones = sampled.copy()
        for edge,h in expanded.items():
            cones[edge] = max(h,cones.get(edge,h))
        point,report["recovery"] = recover(rows,cones,signs,powers,pins,result,free,steps,bounds)
        save()
        if point is not None:
            report["replay"] = replay(point)
            search.lift.save(args.witness,keys,point)
    save()
    print(report,flush=True)


if __name__ == "__main__":
    main()
