"""Complete the projected Fourier–erasure–PPT witness in the sampled rows."""
import argparse
from collections import Counter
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


def describe(pins, rows, widths, factors):
    """Combine rows before taking the width envelope on every omitted key."""
    combined = Counter()
    for i,x in factors:
        for k,c in rows[i][3].items():
            combined[k] += x*c
    inside = {k:c for k,c in combined.items() if c and k in pins}
    outside = {k:c for k,c in combined.items() if c and k not in pins}
    pinned_sum = sum(c*pins[k] for k,c in inside.items())
    outward = sum(abs(c)*core.audit.rational_radius(widths[k]) for k,c in outside.items())
    effort = sum(abs(c)*core.audit.rational_radius(widths[k]) for k,c in inside.items() if k)
    gap = abs(pinned_sum)-outward
    assert gap>0 and effort>0
    return dict(pinned_terms=len(inside),omitted_terms=len(outside),
                pinned_sum=str(pinned_sum),outward_allowance=str(outward),gap=str(gap),
                normalized_pin_displacement_lower_bound=str(gap/effort),
                terms=[[k,str(c)] for k,c in sorted(combined.items()) if c])


def main():
    p = argparse.ArgumentParser()
    p.add_argument("widths")
    p.add_argument("report",type=Path)
    p.add_argument("witness",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    records = json.loads((EXP/"joint-fourier-erasure-projected-rows/result.json").read_text())["assignment"]
    pins = {():Q(1),**{(k,tuple(w)):Q(v) for (k,w),v in records}}
    assert len(records)==896 and len(pins)==897
    rows = [(i,bg,b,row) for i,(bg,b) in enumerate(islice(core.backgrounds(113006),30000),1)
            if (row:=core.relation(bg,b))]
    assert len(rows)==5940
    keys = sorted((set(pins)|{k for _,_,_,r in rows for k in r})-{()})
    widths = core.audit.read_widths(args.widths,keys)
    assert all(pins[k]**2*3**widths[k]<=1 for k in pins if k)
    if args.verify:
        report = json.loads(args.report.read_text())
        if report.get("exact_equation_completion"):
            entries = json.loads(gzip.decompress(args.witness.read_bytes()))
            assert core.replay(pins,entries,keys,rows,widths)==report["nonzero"]
        else:
            index = {i:j for j,(i,*_) in enumerate(rows)}
            factors = [(index[i],Q(x)) for i,x in report["separator"]]
            extra = describe(pins,rows,widths,factors)
            assert core.check_dual(pins,rows,widths,factors,independent=True)==Q(extra["gap"])
            if "derived_form" in report:
                assert json.loads(json.dumps(extra))==report["derived_form"]
            print(json.dumps(extra,separators=(",",":")),flush=True)
        print("exact sampled completion certificate replayed",flush=True)
        return
    shifted = []
    for _,_,_,row in rows:
        new = {k:c for k,c in row.items() if k not in pins}
        offset = sum(c*pins[k] for k,c in row.items() if k in pins)
        if offset:
            new[()] = offset
        shifted.append(new)
    report = dict(seed=113006,sampled_rows=30000,nonempty_rows=len(rows),pins=len(records),
                  coordinates=len(keys))
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    attempts,point,separator = core.solve(pins,rows,widths,shifted,[k for k in keys if k not in pins])
    report["attempts"] = attempts
    if point is not None:
        entries = [[i,str(point[k])] for i,k in enumerate(keys) if point.get(k)]
        report.update(exact_equation_completion=True,
                      nonzero=core.replay(pins,entries,keys,rows,widths))
        args.witness.write_bytes(gzip.compress(json.dumps(entries,separators=(",",":")).encode(),mtime=0))
    if separator:
        report["separator"] = separator
        index = {i:j for j,(i,*_) in enumerate(rows)}
        report["derived_form"] = describe(pins,rows,widths,[(index[i],Q(x)) for i,x in separator])
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    print({k:v for k,v in report.items() if k!="separator"},flush=True)


if __name__ == "__main__":
    main()
