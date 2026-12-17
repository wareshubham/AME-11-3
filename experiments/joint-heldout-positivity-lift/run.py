"""Add second-sample positivity to the verified two-sample lift."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("expanded", EXP / "joint-fourier-expanded-split-lift/run.py")
old = module_from_spec(spec)
spec.loader.exec_module(old)
split, search, earlier = old.split, old.search, old.earlier
spec = spec_from_file_location("adaptive", EXP / "joint-expanded-adaptive-signed-recovery/run.py")
adaptive = module_from_spec(spec)
spec.loader.exec_module(adaptive)
two = old.audit.joint.two


spec = spec_from_file_location("two_site_fit", EXP / "joint-expanded-split-two-site/run.py")
fit = module_from_spec(spec)
spec.loader.exec_module(fit)
spec = spec_from_file_location("heldout_width", EXP / "joint-heldout-width-lift/run.py")
heldout = module_from_spec(spec)
spec.loader.exec_module(heldout)


def additional_constraints(fresh, base, pins, ordinary, expanded, mirrors):
    new = sorted(fresh-set(base)-pins.keys())
    centers = [z for k in (3,4,5,6) for z in islice((j for j in new if j[0]==k),20)]
    distinct = {}
    for z in centers:
        for mask,(a,e),(b,f) in split.splits(z):
            edge = z,*sorted((a,b))
            h = e+f
            if h > max(ordinary.get(edge,-1),expanded.get(edge,-1)):
                distinct.setdefault((edge,h),mask)
    cuts = split.ref.mirrors(mirrors,new)
    closures = {k:split.ref.closures(k,cut) for k,cut in cuts.items()}
    assert len(distinct)==3055 and len(cuts)==80 and sum(map(len,closures.values()))==126
    return distinct,closures


def replay_additional(values, distinct, closures):
    raw = earlier.verify.old
    for ((z,a,b),h),mask in distinct.items():
        side = {i for i in range(2*z[0]) if mask>>i&1}
        left,e = raw.prior.double(z,side)
        right,f = raw.prior.double(z,set(range(2*z[0]))-side)
        assert sorted((left,right))==[a,b] and e+f==h
        u,v = values.get(a,0), values.get(b,0)
        assert min(u,v)>=0 and u*v>=Q(3)**h*values.get(z,0)**2
    for k,terms in closures.items():
        cut = raw.ref.find_cut(k)
        assert cut and set(raw.ref.closure_terms(k,cut))==set(terms)
        value = values.get(k,0)
        assert value>=0
        assert all(value>=Q(3)**(-2*e-n)*values.get(z,0)**2 for z,e,n in terms)
    return dict(split_grams=len(distinct),reflection_signs=len(closures),
                closures=sum(map(len,closures.values())))


def recover(rows, cones, signs, powers, pins, result, free, steps, bounds, cases, movable):
    order = split.ref.order
    tests = []
    best = None
    best_cones = None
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
        failed = [edge for edge,h in cones.items()
                  if values.get(edge[1],0)*values.get(edge[2],0)
                  < Q(3)**h*values.get(edge[0],0)**2]
        repaired = set()
        for z,a,b in failed:
            for k in {a,b} & movable:
                radius = earlier.projection.rational_radius(powers[k],False)
                if values.get(k,0)<radius:
                    values[k] = radius
                    repaired.add(k)
        if repaired:
            info["raised_independent_diagonals"] = len(repaired)
        neg, det = split.audit(values,signs,cones)
        failed = [edge for edge in failed if values.get(edge[1],0)*values.get(edge[2],0)
                  < Q(3)**cones[edge]*values.get(edge[0],0)**2]
        if failed and (best_cones is None or len(failed)<len(best_cones)):
            best_cones = failed
        info.update(negative_diagonals=neg,failed_determinants=det,
                    width_failures=sum(x>1 for x in order.ratios(values,powers).values()),
                    equation_failures=order.residuals(rows,values))
        if neg or det or info["width_failures"] or info["equation_failures"]:
            continue
        failures = adaptive.failed_sectors(cases,values)
        info["signed_failures_before_repair"] = len(failures)
        if failures:
            info["coordinate_repairs"] = adaptive.repair_diagonals(values,cases,rows,cones,signs,pins,powers)
            failures = adaptive.failed_sectors(cases,values)
        info["signed_failures"] = len(failures)
        if not failures:
            return values,tests,[],[]
        if best is None or len(failures)<len(best):
            best = failures
    return None,tests,best or [],best_cones or []



def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("report",type=Path)
    p.add_argument("witness",type=Path)
    p.add_argument("--verify",action="store_true")
    p.add_argument("--previous-report",type=Path)
    args = p.parse_args()
    archive = json.loads((EXP / "joint-fourier-all-supported-splits/result.json").read_text())
    pins = {():Q(1), **{(k,tuple(w)):Q(v) for (k,w),v in archive["assignment"]}}
    training,base,_,closures = split.ref.get_problem(args.mirrors)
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
    anchor_keys = keys
    assert len(anchor_keys)==76547
    fresh = [(i,bg,tail,row)
             for i,(bg,tail) in enumerate(islice(heldout.core.backgrounds(113007),30000),30001)
             if (row:=heldout.core.relation(bg,tail))]
    assert len(training)==5940 and len(fresh)==6567
    rows = training+[row for _,_,_,row in fresh]
    fresh_keys = {k for _,_,_,row in fresh for k in row if k}
    prior_keys = sorted(set(anchor_keys) | fresh_keys)
    assert len(prior_keys)==143972
    new_splits,new_closures = additional_constraints(fresh_keys,base,pins,blocks,expanded,args.mirrors)
    new_cones,new_signs = split.full_model({},new_closures)
    for edge,h in new_splits:
        new_cones[edge] = max(h,new_cones.get(edge,h))
        new_signs.update(edge[1:])
    signs |= new_signs
    for edge,h in new_cones.items():
        sampled[edge] = max(h,sampled.get(edge,h))
    keys = sorted((set(prior_keys)|signs|{k for edge in new_cones for k in edge})-{()})
    incumbent = earlier.read_values(EXP / "joint-heldout-full-sampled-positivity/assignment.json.gz",
                                    prior_keys)
    assert all(incumbent.get(k,0)==v for k,v in pins.items())
    baseline = old.audit.joint.raw_baseline(raw_groups,raw_cases,incumbent,set(prior_keys)|{()})
    powers = earlier.projection.read_widths(args.widths,keys)
    outcomes = json.loads((EXP / "joint-expanded-adaptive-signed-recovery/result.json").read_text())
    selected = {tuple(((k,tuple(w)),e) if k else ((),e) for (k,w),e in item["nodes"])
                for item in outcomes["attempts"][0]["remaining_sectors"]}
    assert len(selected)==1 and selected <= set(sectors)

    def replay(point):
        result = old.full.independent(point,keys,pins,args.widths,True)
        check = old.box_fit.replay(point,keys,pins,training,powers)
        assert check["split_grams"] == count
        entries = [[i,str(point[k])] for i,k in enumerate(keys) if point.get(k)]
        extra = heldout.verify_completion(pins,fresh,keys,powers,entries)
        return dict(result,shared_center_splits=count,projection_grams=len(raw_groups),
                    heldout_rows=30000,heldout_nonempty=len(fresh),heldout_replay=extra,
                    new_positivity=replay_additional(point,new_splits,new_closures),
                    minimum_projection_slacks=two.independent.exact_projections(raw_groups,point))

    if args.verify:
        report = json.loads(args.report.read_text())
        assert json.loads(json.dumps(baseline)) == report["baseline"]
        if "replay" in report:
            assert json.loads(json.dumps(replay(earlier.read_values(args.witness,keys)))) == report["replay"]
        print("Exact combined held-out positivity replay completed",flush=True)
        return

    report = dict(seeds=[113006,113007],coordinates=len(keys),pins=len(pins)-1,
                  sampled_occurrences=60000,nonempty_rows=len(rows),
                  new_coordinates=len(keys)-len(prior_keys),baseline=baseline)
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
    anchor.update(k for (k,_),_ in groups if k)
    forced = {z for z,a,b in sampled if (a in pins and not pins[a]) or (b in pins and not pins[b])}
    assert all(not pins.get(k,0) for k in forced)
    rows.extend({k:Q(1)} for k in sorted(forced-pins.keys()))
    # Remove only cones with a fixed zero diagonal. Their center is fixed by
    # the exact row above, and diagonal signs remain in the coordinate bounds.
    polygon = {edge:h for edge,h in sampled.items()
               if not any(k in pins and not pins[k] for k in edge[1:])}
    report["forced_zero_centers"] = len(forced)
    constrained = set(pins) | {k for row in rows for k in row}
    constrained |= {edge[0] for edge in cones}
    constrained |= {k for _,nodes in cases for k,_ in nodes} | anchor
    movable = signs-constrained-{()}
    report["attempts"] = []
    if args.previous_report:
        prior_report = json.loads(args.previous_report.read_text())
        assert prior_report["coordinates"]==len(keys)
        report["attempts"].extend(prior_report["attempts"])
    for call in range(len(report["attempts"]),3):
        result,free,steps,bounds = fit.propose(rows,polygon,signs,keys,powers,pins,floors,
                                               sectors,incumbent,selected,cuts,anchor)
        attempt = dict(call=call+1,solver=result.message,projection_cuts=len(cuts),
                       cushioned_sectors=len(selected))
        report["attempts"].append(attempt)
        if not result.success:
            break
        attempt["buffer"] = float(result.x[len(free)])
        point,attempt["recovery"],failures,failed_cones = recover(rows,cones,signs,powers,pins,result,
                                                               free,steps,bounds,cases,movable)
        if point is None:
            selected.update(nodes for nodes,_,_ in failures)
            save()
            if failed_cones:
                attempt["failed_cones"] = [list(edge) for edge in failed_cones]
                for edge in failed_cones:
                    for form,constant in search.previous_conditions(
                            {edge:cones[edge]},powers,pins,steps):
                        free_scales = [abs(c)*steps[k] for k,c in form.items() if k not in pins and c]
                        if free_scales:
                            cuts.append((form,constant+max(free_scales)/100000))
                save()
            if not (failures or failed_cones):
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
