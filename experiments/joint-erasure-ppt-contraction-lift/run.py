"""Lift the 123 common erasure and PPT moments through the two-site model."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import gzip
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("two_site_model",EXP/"free-erasure-two-site-lift/run.py")
previous = module_from_spec(spec)
spec.loader.exec_module(previous)
earlier = previous.earlier
search = previous.search


def pins_for(directory, count):
    assignment = json.loads((EXP/directory/"result.json").read_text())["assignment"]
    pins = {():Q(1),**{(k,tuple(w)):Q(v) for (k,w),v in assignment}}
    assert len(pins)==count+1 and len(assignment)==count
    return pins


def check_fixed(pins,widths):
    hits = 0
    # Only called when an exact pin obstruction is reported.
    bound = earlier.projection.read_widths(widths,sorted(set(pins)-{()}))
    assert all(pins[k]**2*3**e<=1 for k,e in bound.items())
    for i,(bg,b) in enumerate(islice(earlier.projection.backgrounds(113006),30000),1):
        row = earlier.projection.relation(bg,b)
        if not row or not row.keys()<=pins.keys():
            continue
        hits += 1
        offset = sum(c*pins[k] for k,c in row.items())
        if offset:
            assert earlier.projection.independent_row(bg,b)==row
            return hits,dict(row=i, background=bg,base=b,residual=str(offset))
    return hits,None


def solve(args,pins):
    split = search.split
    rows,base,_,closures = split.ref.get_problem(args.mirrors)
    complete = [row for row in rows if row.keys()<=pins.keys()]
    if any(sum(c*pins[k] for k,c in row.items()) for row in complete):
        count,witness = check_fixed(pins,args.widths)
        assert witness
        return dict(exact_pin_obstruction=witness,setting="sampled equality",checked=count)

    original = split.ref.load_assignment(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    archived = split.ref.load_assignment(EXP/"six-copy-reflection/assignment.json.gz",base)
    blocks,_,_ = split.collect(base,original,archived)
    cones,signs = split.full_model(blocks,closures)
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20)) for k in (3,4)}
    cases = list(search.raw_cases(centers))
    unique = sorted({nodes for _,nodes in cases})
    old_pins = pins_for("free-erasure-grams",105)
    assert old_pins.keys() <= pins.keys()
    base_keys = earlier.keys_for(base,old_pins,signs,cases)
    old_keys,groups = previous.keys_and_forms(cases,base_keys)
    assert len(old_keys)==64737
    old = earlier.read_values(EXP/"free-erasure-two-site-stable/assignment.json.gz",old_keys)
    assert all(old.get(k,0)==v for k,v in old_pins.items())
    old.update(pins)
    keys = sorted(set(old_keys)|set(pins)-{()})
    exp = earlier.projection.read_widths(args.widths,keys)
    buffer = Q(1,50)
    cuts = []
    initial_bad,_ = previous.joint.propose(old,groups,cuts,buffer)
    report = dict(seed=113006,fixed_moments=len(pins)-1,coordinates=len(keys),
                  complete_fixed_rows=len(complete),starting_projection_failures=initial_bad,
                  initial_cuts=len(cuts),attempts=[])
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    anchor_keys = {k for _,entries in groups for form,_ in entries for k,c in form if k}
    for _ in range(6):
        candidate,info = search.solve("secants",rows,cones,signs,keys,exp,old,set(pins)-{()},
                                       {},unique,cuts,True,anchor_keys)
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
        report["verified_fixed_moments"] = len(pins)-1
        report["exact_lift"] = True
        break
    return report


def equations(args,pins):
    path = EXP/"free-erasure-common-equations/check.py"
    spec = spec_from_file_location("common_equations",path)
    core = module_from_spec(spec)
    spec.loader.exec_module(core)
    rows = []
    for i,(bg,b) in enumerate(islice(core.backgrounds(113006),30000),1):
        row = core.relation(bg,b)
        if row:
            rows.append((i,bg,b,row))
    keys = sorted((set(pins)|{k for _,_,_,r in rows for k in r})-{()})
    widths = earlier.projection.read_widths(args.widths,keys)
    if args.verify:
        saved = json.loads(args.report.read_text())
        if saved.get("exact_equation_completion"):
            entries = json.loads(gzip.decompress(args.witness.read_bytes()))
            assert core.replay(pins,entries,keys,rows,widths)==saved["nonzero"]
        else:
            index = {i:j for j,(i,*_) in enumerate(rows)}
            factors = [(index[i],Q(v)) for i,v in saved["exact_equation_separator"]]
            assert core.check_dual(pins,rows,widths,factors,independent=True)>0
        print("exact sampled equation certificate replayed",flush=True)
        return saved
    reduced = []
    for _,_,_,row in rows:
        lhs = {k:c for k,c in row.items() if k not in pins}
        offset = sum(c*pins[k] for k,c in row.items() if k in pins)
        if offset:
            lhs[()] = offset
        reduced.append(lhs)
    free = [k for k in keys if k not in pins]
    report = dict(rows=30000,nonempty=len(rows),pins=len(pins)-1,coordinates=len(keys))
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    attempts,point,separator = core.solve(pins,rows,widths,reduced,free)
    report["attempts"] = attempts
    if point is not None:
        entries = [[i,str(point[k])] for i,k in enumerate(keys) if point.get(k)]
        report.update(exact_equation_completion=True,
                      nonzero=core.replay(pins,entries,keys,rows,widths))
        args.witness.write_bytes(gzip.compress(json.dumps(entries,separators=(",",":")).encode(),mtime=0))
    if separator:
        report["exact_equation_separator"] = separator
    return report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mirrors")
    parser.add_argument("widths")
    parser.add_argument("report",type=Path)
    parser.add_argument("witness",type=Path)
    parser.add_argument("--verify",action="store_true")
    parser.add_argument("--equations",action="store_true")
    args = parser.parse_args()
    pins = pins_for("joint-erasure-ppt",123)
    if args.verify and args.equations:
        equations(args,pins)
        return
    if args.verify:
        result = previous.replay(args.widths,pins,args.witness)
        assert json.loads(json.dumps(result)) == json.loads(args.report.read_text())["replay"]
        print(result,flush=True)
        return
    report = equations(args,pins) if args.equations else solve(args,pins)
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    print({k:v for k,v in report.items() if k not in ("attempts","replay")},flush=True)


if __name__ == "__main__":
    main()
