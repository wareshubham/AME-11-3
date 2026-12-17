"""Join both equation samples to the archived positivity tests."""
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
    keys = sorted((set(anchor_keys) | {k for _,_,_,row in fresh for k in row})-{()})
    incumbent = earlier.read_values(EXP / "joint-expanded-split-two-site/assignment.json.gz",
                                    anchor_keys)
    assert all(incumbent.get(k,0)==v for k,v in pins.items())
    baseline = old.audit.joint.raw_baseline(raw_groups,raw_cases,incumbent,set(anchor_keys)|{()})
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
                    minimum_projection_slacks=two.independent.exact_projections(raw_groups,point))

    if args.verify:
        report = json.loads(args.report.read_text())
        assert json.loads(json.dumps(baseline)) == report["baseline"]
        if "replay" in report:
            assert json.loads(json.dumps(replay(earlier.read_values(args.witness,keys)))) == report["replay"]
        print("Exact expanded two-site diagnostics or witness replayed",flush=True)
        return

    report = dict(seeds=[113006,113007],coordinates=len(keys),pins=len(pins)-1,
                  sampled_occurrences=60000,nonempty_rows=len(rows),
                  new_coordinates=len(keys)-len(anchor_keys),baseline=baseline)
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
    report["attempts"] = []
    for call in range(5):
        result,free,steps,bounds = fit.propose(rows,sampled,signs,keys,powers,pins,floors,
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
