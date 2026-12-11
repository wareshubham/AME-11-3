"""Fit one rational witness for the positive moment tests through two-site swaps."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]


def load(path, name):
    spec = spec_from_file_location(name,EXP/path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


prior = load("joint-ppt-sampled-positivity/run.py","sampled_positivity")
two = load("free-erasure-two-site-lift/run.py","projection_model")
search, split, earlier = prior.search, prior.split, prior.earlier


def problem(args,pins):
    rows,base,_,closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    archived = split.ref.load_assignment(EXP/"six-copy-reflection/assignment.json.gz",base)
    sampled,_,_ = split.collect(base,original,archived)
    cones,signs = split.full_model(sampled,closures)
    pinned,count = prior.pinned_split.specifications(pins)
    assert count==34435
    for edge,h in pinned.items():
        cones[edge] = max(h,cones.get(edge,h))
    signs |= {k for _,a,b in pinned for k in (a,b)}
    assert not prior.fixed_failures(cones,signs,pins)
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20)) for k in (3,4)}
    cases = list(search.raw_cases(centers))
    unique = sorted({diagrams for _,diagrams in cases})
    prevkeys = earlier.keys_for(base,pins,signs,cases)
    assert len(prevkeys)==64865
    keys,groups = two.keys_and_forms(cases,prevkeys)
    widths = earlier.projection.read_widths(args.widths,keys)
    fit = {edge:h for edge,h in cones.items() if not set(edge)<=pins.keys()}
    return rows,base,original,signs,cones,fit,unique,prevkeys,keys,groups,widths


def replay(args,pins,keys,base,original):
    point = earlier.read_values(args.witness,keys)
    report = prior.raw_replay(point,keys,pins,args.widths,True)
    cases = list(earlier.verify.records(base,original))
    raw = two.independent.all_pairs(cases)
    assert len(raw)==180
    report.update(projection_grams=len(raw),
                  minimum_projection_slacks=two.independent.exact_projections(raw,point))
    return report


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("report",type=Path)
    p.add_argument("witness",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    records = json.loads((EXP/"joint-erasure-ppt/result.json").read_text())["assignment"]
    pins = {():Q(1),**{(k,tuple(w)):Q(v) for (k,w),v in records}}
    assert len(pins)==124
    rows,base,orig,signs,cones,fit,unique,prevkeys,keys,groups,widths = problem(args,pins)
    if args.verify:
        outcome = replay(args,pins,keys,base,orig)
        assert json.loads(json.dumps(outcome)) == json.loads(args.report.read_text())["replay"]
        print("exact certificate replayed",flush=True)
        return
    old = earlier.read_values(EXP/"joint-ppt-sampled-positivity/assignment.json.gz",prevkeys)
    assert all(old.get(k,0)==v for k,v in pins.items())
    buffer = Q(1,50)
    cuts = []
    audit = two.audit_old(old,groups,set(prevkeys)|{()})
    two.joint.propose(old,groups,cuts,buffer)
    report = dict(coordinates=len(keys),pins=len(records),buffer=str(buffer),incumbent=audit,
                  initial_cuts=len(cuts),attempts=[])
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    anchor = {k for _,entries in groups for form,_ in entries for k,c in form if k}
    for _ in range(6):
        v,info = search.solve("secants",rows,fit,signs,keys,widths,old,set(pins)-{()},
                              {},unique,cuts,True,anchor)
        report["attempts"].append(info)
        if v is not None:
            before = len(cuts)
            failed,worst = two.joint.propose(v,groups,cuts,buffer)
            info.update(failed_projections=failed,worst_slack=worst,added_cuts=len(cuts)-before)
            old = v
        args.report.write_text(json.dumps(report,indent=2)+"\n")
        print(info,flush=True)
        if v is None:
            break
        if failed:
            continue
        assert split.audit(v,signs,cones)==(0,0)
        assert all(v.get(k,0)==x for k,x in pins.items())
        assert all(two.evaluate(v,d,forms)>=0 for d,forms in groups)
        search.lift.save(args.witness,keys,v)
        report["replay"] = replay(args,pins,keys,base,orig)
        report["exact_lift"] = True
        args.report.write_text(json.dumps(report,indent=2)+"\n")
        print(report["replay"],flush=True)
        break


if __name__ == "__main__":
    main()
