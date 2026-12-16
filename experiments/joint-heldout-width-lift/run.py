"""Test a joint width-bounded lift for both fixed samples."""
import argparse
from fractions import Fraction as Q
import gzip
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("row_projection", EXP / "joint-fourier-exact-row-projection/run.py")
projection = module_from_spec(spec)
spec.loader.exec_module(projection)
core = projection.core


def instance(widths):
    archive = json.loads((EXP / "joint-fourier-all-supported-splits/result.json").read_text())
    pins = {(): Q(1), **projection.decode(archive["assignment"])}
    rows = [(i+offset,bg,tail,row)
            for seed,offset in ((113006,0),(113007,30000))
            for i,(bg,tail) in enumerate(islice(core.backgrounds(seed),30000),1)
            if (row:=core.relation(bg,tail))]
    assert len(pins)==897 and len(rows)==12507
    keys = sorted(({k for _,_,_,r in rows for k in r} | pins.keys())-{()})
    powers = core.audit.read_widths(widths,keys)
    return pins,rows,keys,powers


def verify_completion(pins, rows, keys, powers, entries):
    nonzero = core.replay(pins,entries,keys,rows,powers)
    values = {():Q(1), **{keys[i]:Q(v) for i,v in entries}}
    ids = {i:(bg,tail,row) for i,bg,tail,row in rows}
    previous = json.loads((EXP / "joint-expanded-heldout-equations/result.json").read_text())
    independent = []
    checked_keys = set()
    for cert in previous["full_assignment"]["certificates"].values():
        index = 30001 + cert["sample_index_zero_based"]
        background,tail,row = ids[index]
        rebuilt = core.audit.independent_row(background,tail)
        assert rebuilt==row
        assert sum(c*values.get(k,0) for k,c in rebuilt.items())==0
        independent.append(index)
        checked_keys.update(k for k in row if k)
    for k in checked_keys:
        e = core.audit.independent_width(k)
        assert e==powers[k] and values.get(k,0)**2*3**e<=1
    return dict(nonzero=nonzero, independently_reduced_rows=sorted(independent),
                independently_checked_widths=len(checked_keys))


def verify_separator(pins, rows, powers, separator):
    indices = {index:i for i,(index,*_) in enumerate(rows)}
    weights = [(indices[index],Q(v)) for index,v in separator]
    gap = core.check_dual(pins,rows,powers,weights,independent=True)
    assert gap>0
    return str(gap)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("widths")
    parser.add_argument("report",type=Path)
    parser.add_argument("witness",type=Path)
    parser.add_argument("--verify",action="store_true")
    args = parser.parse_args()
    pins,rows,keys,powers = instance(args.widths)
    if args.verify:
        report = json.loads(args.report.read_text())
        if "completion" in report:
            payload = json.loads(gzip.decompress(args.witness.read_bytes()))
            assert verify_completion(pins,rows,keys,powers,payload)==report["completion"]
        else:
            assert verify_separator(pins,rows,powers,report["separator"])==report["outward_gap"]
        print("Exact joint width certificate replayed",flush=True)
        return

    report = dict(seeds=[113006,113007],sampled_occurrences=60000,nonempty_rows=len(rows),
                  coordinates=len(keys),pins=len(pins)-1)
    def save():
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    save()
    reduced = []
    for _,_,_,row in rows:
        unknown = {k:c for k,c in row.items() if k not in pins}
        known = sum(c*pins[k] for k,c in row.items() if k in pins)
        if known:
            unknown[()] = known
        reduced.append(unknown)
    attempts,point,separator = core.solve(pins,rows,powers,reduced,[k for k in keys if k not in pins])
    report["attempts"] = attempts
    save()
    if point is not None:
        entries = [[i,str(point[k])] for i,k in enumerate(keys) if point.get(k)]
        report["completion"] = verify_completion(pins,rows,keys,powers,entries)
        args.witness.write_bytes(gzip.compress(json.dumps(entries,separators=(",",":")).encode(),mtime=0))
    elif separator is not None:
        report["separator"] = separator
        report["outward_gap"] = verify_separator(pins,rows,powers,separator)
    save()
    print({k:v for k,v in report.items() if k!="separator"},flush=True)


if __name__ == "__main__":
    main()
