"""Extend the fully supported point to sampled inequalities on omitted moments."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("sampled_reflection",EXP/"joint-fourier-reflection-lift/run.py")
prev = module_from_spec(spec)
spec.loader.exec_module(prev)
earlier,search,split = prev.earlier,prev.search,prev.split


def outward_audit(rows,cones,signs,pins,widths):
    upper = {k:earlier.projection.rational_radius(e) for k,e in widths.items()}
    lower = {k:Q(0) if k in signs else -v for k,v in upper.items()}
    lower.update(pins)
    upper.update(pins)
    before = lower.copy()
    origin = {}
    for (z,a,b),h in cones.items():
        if z not in pins or not pins[z]:
            continue
        target = Q(3)**h*pins[z]**2
        for k,other in ((a,b),(b,a)):
            if upper[other]<=0:
                return dict(impossible_gram=[z,a,b,h],upper=str(upper[other]))
            bound = target/upper[other]
            if bound>lower[k]:
                lower[k] = bound
                origin[k] = [z,a,b,h]
    for k,lo in lower.items():
        if lo>upper[k]:
            return dict(impossible_bound=k,lower=str(lo),upper=str(upper[k]),source=origin[k])
    bad = 0
    for row in rows:
        lower_sum = sum(c*(lower[k] if c>0 else upper[k]) for k,c in row.items())
        upper_sum = sum(c*(upper[k] if c>0 else lower[k]) for k,c in row.items())
        bad += not lower_sum<=0<=upper_sum
    return dict(tightened_diagonals=sum(lower[k]>v for k,v in before.items()),
                excluded_row_occurrences=bad)


def independent(values,order,pins,widths,signed):
    verify = earlier.verify
    rows,base,_,diagrams = verify.old.load_six()
    original = verify.old.ref.load(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    checks = verify.old.verify_six(rows,base,order,diagrams,values,widths)
    assert all(values.get(k,0)==v for k,v in pins.items())
    if signed:
        cases = list(verify.records(base,original))
        assert len(cases)==1980 and not earlier.direct_swap(cases,values)
    checks.update(pins=len(pins)-1,signed_sector_determinants=3960 if signed else 0)
    return checks


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("report",type=Path)
    p.add_argument("witness",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    source = EXP/"joint-fourier-fixed-support-positivity"
    pins = {():Q(1),**{(k,tuple(w)):Q(x) for (k,w),x in
                        json.loads((source/"result.json").read_text())["assignment"]}}
    rows,base,_,terms = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    prior = split.ref.load_assignment(EXP/"six-copy-reflection/assignment.json.gz",base)
    blocks,_,_ = split.collect(base,original,prior)
    cones,signs = split.full_model(blocks,terms)
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20)) for k in (3,4)}
    cases = list(search.raw_cases(centers))
    unique = sorted({nodes for _,nodes in cases})
    order = earlier.keys_for(base,pins,signs,cases)
    widths = earlier.projection.read_widths(args.widths,order)
    assert not prev.old.fixed_failures(cones,signs,pins)
    assert not earlier.direct_swap([(k,nodes) for k,nodes in cases if all(z in pins for z,_ in nodes)],pins)
    if args.verify:
        saved = json.loads(args.report.read_text())
        point = earlier.read_values(args.witness,order)
        assert independent(point,order,pins,args.widths,saved["signed"])==saved["replay"]
        print("exact full reflection certificate replayed",flush=True)
        return

    # This reference is only a starting value. The pinned coordinates come
    # from the supported joint witness rather than from the earlier lift.
    old_order = sorted((set(base)|set(pins))-{()})
    reference = earlier.read_values(EXP/"joint-fourier-affine-completion/assignment.json.gz",old_order)
    reference.update(pins)
    needed = {edge:h for edge,h in cones.items() if not set(edge)<=pins.keys()}
    report = dict(seed=113006,pins=len(pins)-1,coordinates=len(order),
                  outward_audit=outward_audit(rows,cones,signs,pins,widths),attempts=[])
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    exact = None
    for signed in (False,True):
        point,info = search.solve("secants",rows,needed,signs,order,widths,reference,
                                  set(pins)-{()}, {},unique if signed else [],anchor=signed)
        report["attempts"].append(dict(signed=signed,**info))
        args.report.write_text(json.dumps(report,indent=2)+"\n")
        print(info,flush=True)
        if point is not None:
            assert split.audit(point,signs,cones)==(0,0)
            assert not signed or not earlier.direct_swap(cases,point)
            exact = reference = point
            report["signed"] = signed
    if exact is not None:
        report["replay"] = independent(exact,order,pins,args.widths,report["signed"])
        report["exact_completion"] = True
        search.lift.save(args.witness,order,exact)
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    print({k:v for k,v in report.items() if k!="attempts"},flush=True)


if __name__ == "__main__":
    main()
