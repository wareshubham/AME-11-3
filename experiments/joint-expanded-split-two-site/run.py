"""Join the expanded signed split witness to the two-site projections."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import chain, islice
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, vstack

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("expanded", EXP / "joint-fourier-expanded-split-lift/run.py")
old = module_from_spec(spec)
spec.loader.exec_module(old)
split, search, earlier = old.split, old.search, old.earlier
spec = spec_from_file_location("adaptive", EXP / "joint-expanded-adaptive-signed-recovery/run.py")
adaptive = module_from_spec(spec)
spec.loader.exec_module(adaptive)
two = old.audit.joint.two


def propose(rows, sampled, signs, keys, powers, pins, floors, sectors, incumbent, selected, cuts, anchor):
    free = sorted(set(keys) - pins.keys())
    steps = {k: Q(1,3**(powers[k]//2)) for k in free}
    positions = {k: i for i,k in enumerate(free)}
    radius = {k: earlier.projection.rational_radius(powers[k],False) for k in free}
    bounds = {k: (floors.get(k, Q(0) if k in signs else -radius[k])/steps[k],
                  radius[k]/steps[k]) for k in free}

    def matrix(lines, buffered):
        row_indices, columns, entries, rhs = [], [], [], []
        for form, constant, cushion in lines:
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
            rhs.append(float(-constant/scale-cushion))
        return coo_matrix((entries,(row_indices,columns)),
                          shape=(len(rhs),len(free)+1)).tocsr(),rhs

    eq, rhs = matrix(((row,Q(0),Q(0)) for row in rows),False)
    variable_cones = {edge:h for edge,h in sampled.items() if not set(edge)<=pins.keys()}
    positive_floors = (({k:Q(-1)},v) for k,v in floors.items() if v>0)
    inequalities = chain(search.previous_conditions(variable_cones,powers,pins,steps),
                         positive_floors)
    sector_lines = ((form,constant,Q(1,100000) if nodes in selected else Q(0))
                    for nodes in sectors
                    for form,constant in search.sector_conditions([nodes],pins,steps,incumbent))
    ub, caps = matrix(chain(((form,constant,Q(0)) for form,constant in chain(inequalities,cuts)),
                            sector_lines),True)
    anchored = sorted(set(free) & anchor)
    objective = np.ones(len(free)+1+len(anchored))
    objective[:len(free)] = 0
    objective[len(free)] = -1000000
    eq = hstack((eq,coo_matrix((eq.shape[0],len(anchored))))).tocsr()
    ub = hstack((ub,coo_matrix((ub.shape[0],len(anchored))))).tocsr()
    rr, cc, weights = [], [], []
    for j,key in enumerate(anchored):
        for sign in (1,-1):
            rr.extend([len(caps)-ub.shape[0]]*2)
            cc.extend((positions[key],len(free)+1+j))
            weights.extend((sign,-1))
            caps.append(float(sign*incumbent.get(key,0)/steps[key]))
    distances = coo_matrix((weights,(rr,cc)),shape=(2*len(anchored),len(objective)))
    ub = vstack((ub,distances)).tocsr()
    result = linprog(objective,A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=caps,
                     bounds=[tuple(map(float,bounds[k])) for k in free]+[(0,1e-5)]
                            +[(0,None)]*len(anchored),
                     method="highs", options=dict(time_limit=45,
                         primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10))
    return result,free,steps,bounds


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
    previous_keys = sorted((set(base)|set(pins)|signs)-{()})
    assert len(previous_keys) == 76444
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20))
               for k in (3,4)}
    cases = list(search.raw_cases(centers))
    assert len(cases) == 1980
    sectors = sorted({nodes for _,nodes in cases})
    signed_keys = earlier.keys_for(base,pins,signs,cases)
    assert len(signed_keys) == 76487
    keys,groups = two.keys_and_forms(cases,signed_keys)
    raw_cases = list(earlier.verify.records(base,original))
    raw_groups = two.independent.all_pairs(raw_cases)
    assert len(groups)==len(raw_groups)==180
    assert set(keys)==set(signed_keys)|{k for nodes,_ in raw_groups for k,_ in nodes if k}
    incumbent = earlier.read_values(EXP / "joint-expanded-adaptive-signed-recovery/assignment.json.gz",
                                    signed_keys)
    assert all(incumbent.get(k,0)==v for k,v in pins.items())
    baseline = old.audit.joint.raw_baseline(raw_groups,raw_cases,incumbent,set(signed_keys)|{()})
    powers = earlier.projection.read_widths(args.widths,keys)
    outcomes = json.loads((EXP / "joint-expanded-adaptive-signed-recovery/result.json").read_text())
    selected = {tuple(((k,tuple(w)),e) if k else ((),e) for (k,w),e in item["nodes"])
                for item in outcomes["attempts"][0]["remaining_sectors"]}
    assert len(selected)==1 and selected <= set(sectors)

    def replay(point):
        result = old.full.independent(point,keys,pins,args.widths,True)
        check = old.box_fit.replay(point,keys,pins,rows,powers)
        assert check["split_grams"] == count
        return dict(result,shared_center_splits=count,projection_grams=len(raw_groups),
                    minimum_projection_slacks=two.independent.exact_projections(raw_groups,point))

    if args.verify:
        report = json.loads(args.report.read_text())
        assert json.loads(json.dumps(baseline)) == report["baseline"]
        if "replay" in report:
            assert json.loads(json.dumps(replay(earlier.read_values(args.witness,keys)))) == report["replay"]
        print("Exact expanded two-site diagnostics or witness replayed",flush=True)
        return

    report = dict(seed=113006,coordinates=len(keys),pins=len(pins)-1,
                  new_coordinates=len(keys)-len(signed_keys),baseline=baseline)
    def save():
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    save()
    inward = {k:earlier.projection.rational_radius(powers[k],False) for k in keys if k not in pins}
    floors = old.box_fit.box(expanded,pins,inward)
    cones = sampled.copy()
    for edge,h in expanded.items():
        cones[edge] = max(h,cones.get(edge,h))
    cuts = []
    padding = Q(1,50)
    two.joint.propose(incumbent,groups,cuts,padding)
    anchor = {k for _,terms in groups for form,_ in terms for k,_ in form if k}
    report["attempts"] = []
    for call in range(5):
        result,free,steps,bounds = propose(rows,sampled,signs,keys,powers,pins,floors,
                                           sectors,incumbent,selected,cuts,anchor)
        attempt = dict(call=call+1,solver=result.message,projection_cuts=len(cuts),
                       cushioned_sectors=len(selected))
        report["attempts"].append(attempt)
        if not result.success:
            break
        attempt["buffer"] = float(result.x[len(free)])
        point,attempt["recovery"],failures = adaptive.recover(rows,cones,signs,powers,pins,result,
                                                             free,steps,bounds,cases)
        if point is None:
            selected.update(nodes for nodes,_,_ in failures)
            save()
            if not failures:
                break
            continue
        failed,worst = two.joint.propose(point,groups,cuts,padding)
        attempt.update(failed_projections=failed,worst_projection_slack=worst)
        save()
        print({k:v for k,v in attempt.items() if k!="worst_projection_slack"},flush=True)
        if not failed:
            report["replay"] = replay(point)
            search.lift.save(args.witness,keys,point)
            break
        incumbent = point
    save()
    print(report,flush=True)


if __name__ == "__main__":
    main()
