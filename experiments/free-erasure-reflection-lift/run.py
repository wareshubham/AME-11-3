"""Extend the fixed erasure witness through reflection and swap constraints."""
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
from pathlib import Path
import argparse
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
SECTORS = EXP/"joint-single-site-sectors"
sys.path.insert(0, str(SECTORS))
import search_joint as search


def load_module(filename, name):
    spec = spec_from_file_location(name, filename)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


projection = load_module(EXP/"free-erasure-lift-audit/check.py", "lift_projection")
verify = load_module(SECTORS/"replay.py", "sector_replay")


def row_keys(rows):
    return sorted({k for row in rows for k in row if k})


def old_reference(base, pins):
    entries = json.loads(gzip.decompress((EXP/"free-erasure-common-equations/assignment.json.gz").read_bytes()))
    previous = sorted(set(base)|set(pins)-{()})
    assert len(previous)==64338
    old = {previous[i]:Q(x) for i,x in entries}
    assert all(old.get(k,0)==v for k,v in pins.items() if k)
    return {():Q(1),**old}


def keys_for(base, pins, diagonals, sectors):
    return sorted((set(base)|set(pins)|set(diagonals)
                   |{k for _,nodes in sectors for k,_ in nodes})-{()})


def direct_swap(cases, values):
    bad = Counter()
    for k,nodes in cases:
        g,h,d,t = [values.get(z,0)/Q(3**e) for z,e in nodes]
        for sign in (1,-1):
            lower = d+sign*t
            if lower-(g+sign*h)**2/(1+Q(sign,3))<0:
                bad[f"{k}:{sign}"] += 1
    return dict(bad)


def read_values(path, keys):
    entries = json.loads(gzip.decompress(path.read_bytes()))
    assert [i for i,_ in entries] == sorted({i for i,_ in entries})
    assert all(type(i) is int and 0 <= i < len(keys) for i,_ in entries)
    return {():Q(1),**{keys[i]:Q(x) for i,x in entries}}


def replay(widths, pins, path):
    rows,base,core,records = verify.old.load_six()
    original = verify.old.ref.load(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    cases = list(verify.records(base,original))
    keys = keys_for(base,pins,core,cases)
    values = read_values(path,keys)
    assert all(values.get(k,0)==x for k,x in pins.items())
    result = verify.old.verify_six(rows,base,keys,records,values,widths)
    assert len(cases)==1980
    failures = direct_swap(cases,values)
    assert not failures, failures
    result.update(pins=len(pins)-1, signed_sector_determinants=2*len(cases))
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mirrors")
    parser.add_argument("widths")
    parser.add_argument("result",type=Path)
    parser.add_argument("witness",type=Path)
    parser.add_argument("--verify",action="store_true")
    args = parser.parse_args()
    pins = projection.load(EXP/"free-erasure-grams/result.json")
    if args.verify:
        result = replay(args.widths,pins,args.witness)
        saved = json.loads(args.result.read_text())
        assert result==saved["independent_replay"]
        print(result,flush=True)
        return

    split = search.split
    rows,base,_,closures = split.ref.get_problem(args.mirrors)
    assert row_keys(rows)==base
    original = split.ref.load_assignment(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    prior = split.ref.load_assignment(EXP/"six-copy-reflection/assignment.json.gz",base)
    blocks,counts,_ = split.collect(base,original,prior)
    cones,signs = split.full_model(blocks,closures)
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20)) for k in (3,4)}
    cases = list(search.raw_cases(centers))
    unique = sorted({nodes for _,nodes in cases})
    keys = keys_for(base,pins,signs,cases)
    exponents = projection.read_widths(args.widths,keys)
    old = old_reference(base,pins)
    assert len(cases)==1980 and len(closures)==284
    result = dict(seed=113006,pins=len(pins)-1,coordinates=len(keys),split_grams=counts["splits"],
                  reflection_signs=len(closures),closure_checks=sum(map(len,closures.values())),
                  signed_sector_tests=2*len(cases),attempts=[])
    args.result.write_text(json.dumps(result,indent=2)+"\n")
    for displacement in (True,False):
        point,info = search.solve("secants",rows,cones,signs,keys,exponents,old,set(pins)-{()},
                                  {},unique,anchor=displacement)
        result["attempts"].append(dict(displacement=displacement,**info))
        args.result.write_text(json.dumps(result,indent=2)+"\n")
        print(result["attempts"][-1],flush=True)
        if point is None:
            continue
        assert all(point.get(k,0)==v for k,v in pins.items())
        assert not search.sector_audit(cases,point)
        assert split.audit(point,signs,cones)==(0,0)
        assert all(not sum(a*point.get(k,0) for k,a in row.items()) for row in rows)
        assert all(point.get(k,0)**2*3**e<=1 for k,e in exponents.items())
        search.lift.save(args.witness,keys,point)
        result["independent_replay"] = replay(args.widths,pins,args.witness)
        result["exact_lift"] = True
        args.result.write_text(json.dumps(result,indent=2)+"\n")
        print(result["independent_replay"],flush=True)
        break


if __name__ == "__main__":
    main()
