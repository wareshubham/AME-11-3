"""Retain the projection displacement objective across all LP rounds."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
from pathlib import Path
import argparse
import json

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("previous_two_site",EXP/"free-erasure-two-site-lift/run.py")
previous = module_from_spec(spec)
spec.loader.exec_module(previous)
earlier = previous.earlier
search = previous.search


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mirrors")
    parser.add_argument("widths")
    parser.add_argument("report",type=Path)
    parser.add_argument("witness",type=Path)
    parser.add_argument("--verify",action="store_true")
    args = parser.parse_args()
    pins = earlier.projection.load(EXP/"free-erasure-grams/result.json")
    if args.verify:
        exact = previous.replay(args.widths,pins,args.witness)
        assert json.loads(json.dumps(exact)) == json.loads(args.report.read_text())["replay"]
        print(exact,flush=True)
        return
    split = search.split
    rows,base,_,closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    archived = split.ref.load_assignment(EXP/"six-copy-reflection/assignment.json.gz",base)
    blocks,_,_ = split.collect(base,original,archived)
    cones,signs = split.full_model(blocks,closures)
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20)) for k in (3,4)}
    cases = list(search.raw_cases(centers))
    unique = sorted({nodes for _,nodes in cases})
    prevkeys = earlier.keys_for(base,pins,signs,cases)
    keys,groups = previous.keys_and_forms(cases,prevkeys)
    old = earlier.read_values(EXP/"free-erasure-reflection-lift/assignment.json.gz",prevkeys)
    assert all(old.get(k,0)==x for k,x in pins.items())
    exp = earlier.projection.read_widths(args.widths,keys)
    cuts = []
    buffer = Q(1,50)
    previous.joint.propose(old,groups,cuts,buffer)
    report = dict(seed=113006,pins=len(pins)-1,coordinates=len(keys),buffer=str(buffer),
                  initial_cuts=len(cuts),attempts=[])
    anchor_keys = {k for _,entries in groups for form,_ in entries for k,c in form if k}
    for _ in range(8):
        candidate,info = search.solve("secants",rows,cones,signs,keys,exp,old,
                                       set(pins)-{()}, {},unique,cuts,True,anchor_keys)
        report["attempts"].append(info)
        if candidate is not None:
            before = len(cuts)
            failed,worst = previous.joint.propose(candidate,groups,cuts,buffer)
            info.update(failed_projections=failed,worst_projection_slack=worst,
                        added_cuts=len(cuts)-before)
            old = candidate
        args.report.write_text(json.dumps(report,indent=2)+"\n")
        print(info,flush=True)
        if candidate is None:
            break
        if failed:
            continue
        assert all(candidate.get(k,0)==v for k,v in pins.items())
        assert all(previous.evaluate(candidate,d,f)>=0 for d,f in groups)
        search.lift.save(args.witness,keys,candidate)
        report["replay"] = previous.replay(args.widths,pins,args.witness)
        report["exact_lift"] = True
        args.report.write_text(json.dumps(report,indent=2)+"\n")
        print(report["replay"],flush=True)
        break


if __name__ == "__main__":
    main()
