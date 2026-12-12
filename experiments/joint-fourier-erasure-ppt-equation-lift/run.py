"""Test the pinned Fourier, erasure and PPT witness on sampled equations."""
import argparse
from fractions import Fraction as Q
import gzip
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("common_equations",EXP/"free-erasure-common-equations/check.py")
core = module_from_spec(spec)
spec.loader.exec_module(core)


def pinned_check(rows,pins,widths):
    fixed = [(i,bg,b,row) for i,bg,b,row in rows if row.keys()<=pins.keys()]
    failed = []
    for i,bg,b,row in fixed:
        residual = sum(c*pins[k] for k,c in row.items())
        if residual:
            budget = sum(abs(c)*core.audit.rational_radius(widths[k])
                         for k,c in row.items() if k)
            assert budget>0
            failed.append((abs(residual)/budget,i,bg,b,row,residual,budget))
    classes = {}
    for item in failed:
        terms = tuple(sorted(item[4].items()))
        normalized = tuple((k,c/terms[0][1]) for k,c in terms)
        classes.setdefault(normalized,[]).append(item)
    report = dict(fully_pinned=len(fixed),failed_fully_pinned=len(failed),
                  distinct_failed_equations=len(classes),certificates=[])
    for terms,occurrences in classes.items():
        ratio,i,bg,b,row,residual,budget = max(occurrences,key=lambda x:(x[0],-x[1]))
        rebuilt = core.audit.independent_row(bg,b)
        assert rebuilt==row
        assert all(core.audit.independent_width(k)==widths[k] for k in rebuilt if k)
        report["certificates"].append(dict(index=i,background=bg,base=b,
            form=[[k,str(c)] for k,c in sorted(row.items())],
            normalized_form=[[k,str(c)] for k,c in terms],occurrences=len(occurrences),
            residual=str(residual),outward_budget=str(budget),
            relative_displacement_lower_bound=str(ratio)))
    return report


def main():
    p = argparse.ArgumentParser()
    p.add_argument("widths")
    p.add_argument("report",type=Path)
    p.add_argument("witness",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    data = json.loads((EXP/"joint-free-fourier-erasure-ppt/result.json").read_text())["assignment"]
    pins = {():Q(1),**{(k,tuple(w)):Q(v) for (k,w),v in data}}
    assert len(pins)==897
    pin_keys = sorted(set(pins)-{()})
    widths = core.audit.read_widths(args.widths,pin_keys)
    rows = []
    for i,(bg,b) in enumerate(islice(core.backgrounds(113006),30000),1):
        row = core.relation(bg,b)
        if row:
            rows.append((i,bg,b,row))
    report = dict(rows=30000,nonempty=len(rows),pins=len(pins)-1)
    report.update(pinned_check(rows,pins,widths))
    if report["certificates"]:
        if args.verify:
            assert json.loads(json.dumps(report))==json.loads(args.report.read_text())
        else:
            args.report.write_text(json.dumps(report,indent=2)+"\n")
        print(report,flush=True)
        return

    keys = sorted((set(pins)|{k for _,_,_,r in rows for k in r})-{()})
    widths.update(core.audit.read_widths(args.widths,sorted(set(keys)-set(widths))))
    if args.verify:
        saved = json.loads(args.report.read_text())
        if saved.get("exact_completion"):
            entries = json.loads(gzip.decompress(args.witness.read_bytes()))
            assert core.replay(pins,entries,keys,rows,widths)==saved["nonzero"]
        else:
            slots = {i:j for j,(i,*_) in enumerate(rows)}
            multipliers = [(slots[i],Q(x)) for i,x in saved["separator"]]
            assert core.check_dual(pins,rows,widths,multipliers,independent=True)>0
        print("exact equation certificate replayed",flush=True)
        return
    reduced = []
    for _,_,_,row in rows:
        r = {k:c for k,c in row.items() if k not in pins}
        pinned_sum = sum(c*pins[k] for k,c in row.items() if k in pins)
        if pinned_sum:
            r[()] = pinned_sum
        reduced.append(r)
    report["coordinates"] = len(keys)
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    attempts,point,separator = core.solve(pins,rows,widths,reduced,[k for k in keys if k not in pins])
    report["attempts"] = attempts
    if point is not None:
        entries = [[i,str(point[k])] for i,k in enumerate(keys) if point.get(k)]
        report.update(exact_completion=True,nonzero=core.replay(pins,entries,keys,rows,widths))
        args.witness.write_bytes(gzip.compress(json.dumps(entries,separators=(",",":")).encode(),mtime=0))
    if separator:
        report["separator"] = separator
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    print({k:v for k,v in report.items() if k!="separator"},flush=True)


if __name__ == "__main__":
    main()
