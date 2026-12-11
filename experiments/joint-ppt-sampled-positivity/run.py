"""Lift both split families with fixed erasure–PPT moments."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("pinned_split_lift",EXP/"joint-ppt-equations-splits/run.py")
pinned_split = module_from_spec(spec)
spec.loader.exec_module(pinned_split)
earlier = pinned_split.previous
search = earlier.search
split = search.split


def raw_replay(values, keys, pins, widths, signed):
    verify = earlier.verify
    rows,base,_,records = verify.old.load_six()
    powers = earlier.projection.read_widths(widths,keys)
    report = pinned_split.replay(values,keys,pins,rows,powers)
    prior = verify.old.verify_six(rows,base,keys,records,values,widths)
    orig = verify.old.ref.load(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    cases = list(verify.records(base,orig))
    assert len(cases)==1980
    if signed:
        assert not earlier.direct_swap(cases,values)
    report.update(sampled_split_grams=prior["split_grams"],reflection_signs=prior["signs"],
                  closures=prior["closures"],signed_sector_tests=3960 if signed else 0)
    return report


def fixed_failures(cones, signs, pins):
    failures = []
    for z in sorted(signs&pins.keys()):
        if pins[z]<0:
            failures.append(dict(sign=z,value=str(pins[z])))
    for (z,a,b),h in cones.items():
        if {z,a,b}<=pins.keys():
            d = pins[a]*pins[b]-Q(3)**h*pins[z]**2
            if d<0:
                failures.append(dict(center=z,left=a,right=b,exponent=h,determinant=str(d)))
    return failures


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("report",type=Path)
    p.add_argument("witness",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    data = json.loads((EXP/"joint-erasure-ppt/result.json").read_text())["assignment"]
    pins = {():Q(1),**{(k,tuple(w)):Q(x) for (k,w),x in data}}
    rows,base,_,closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    prior = split.ref.load_assignment(EXP/"six-copy-reflection/assignment.json.gz",base)
    sampled,_,_ = split.collect(base,original,prior)
    old_cones,signs = split.full_model(sampled,closures)
    pinned,count = pinned_split.specifications(pins)
    assert count==34435
    new_diags = {k for _,a,b in pinned for k in (a,b)}
    pinned_order = sorted((set(base)|set(pins)|new_diags)-{()})
    old = earlier.read_values(EXP/"joint-ppt-equations-splits/assignment.json.gz",pinned_order)
    assert all(old.get(k,0)==v for k,v in pins.items())
    assert split.audit(old,new_diags,pinned)==(0,0)
    constraints = old_cones.copy()
    for edge,h in pinned.items():
        constraints[edge] = max(h,constraints.get(edge,h))
    signs |= new_diags
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20)) for k in (3,4)}
    cases = list(search.raw_cases(centers))
    unique = sorted({diagrams for _,diagrams in cases})
    keys = sorted((set(pinned_order)|signs|{k for _,nodes in cases for k,_ in nodes})-{()})
    widths = earlier.projection.read_widths(args.widths,keys)
    if args.verify:
        result = json.loads(args.report.read_text())
        values = earlier.read_values(args.witness,keys)
        assert raw_replay(values,keys,pins,args.widths,result["signed"])==result["replay"]
        print("exact shared sampled positivity witness replayed",flush=True)
        return
    failures = fixed_failures(constraints,signs,pins)
    fixed_sectors = [(k,nodes) for k,nodes in cases if all(z in pins for z,_ in nodes)]
    signed_fail = earlier.direct_swap(fixed_sectors,pins)
    report = dict(pins=len(pins)-1,coordinates=len(keys),merged_gram_constraints=len(constraints),
                  fixed_failures=failures,fully_pinned_sectors=len(fixed_sectors),
                  fixed_sector_failures=signed_fail,attempts=[])
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    if failures:
        print(report,flush=True)
        return
    fit = {edge:h for edge,h in constraints.items() if not set(edge)<=pins.keys()}
    best = None
    for signed in (False,True):
        if signed and signed_fail:
            break
        ans,info = search.solve("secants",rows,fit,signs,keys,widths,old,set(pins)-{()},
                                {},unique if signed else [],anchor=signed)
        report["attempts"].append(dict(signed=signed,**info))
        args.report.write_text(json.dumps(report,indent=2)+"\n")
        print(report["attempts"][-1],flush=True)
        if ans is None:
            continue
        assert split.audit(ans,signs,constraints)==(0,0)
        assert not signed or not earlier.direct_swap(cases,ans)
        report["signed"] = signed
        best = old = ans
    if best is not None:
        report["replay"] = raw_replay(best,keys,pins,args.widths,report["signed"])
        search.lift.save(args.witness,keys,best)
        report["exact_completion"] = True
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    print({k:v for k,v in report.items() if k!="attempts"},flush=True)


if __name__ == "__main__":
    main()
