"""Audit held-out six-copy equations against the two archived fixed sets."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("expanded", EXP / "joint-expanded-split-two-site/run.py")
expanded = module_from_spec(spec)
spec.loader.exec_module(expanded)
earlier, search, split, two = expanded.earlier, expanded.search, expanded.split, expanded.two
projection = earlier.projection


def normal(row):
    pairs = sorted(row.items())
    scale = pairs[0][1]
    return tuple((k, c/scale) for k,c in pairs)


def audit(rows, known, powers):
    counts = Counter(tested=0, fully_specified=0, excluded=0, fully_specified_excluded=0)
    selections = {}
    for i,bg,tail,row in rows:
        terms = [(k,c) for k,c in row.items() if k not in known]
        fixed = sum(c*known[k] for k,c in row.items() if k in known)
        allowance = sum(abs(c)*projection.rational_radius(powers[k]) for k,c in terms)
        complete = not terms
        counts["tested"] += 1
        counts["fully_specified"] += complete
        if abs(fixed)<=allowance:
            continue
        counts["excluded"] += 1
        counts["fully_specified_excluded"] += complete
        label = "fully_specified" if complete else "width_bounded"
        rank = len(terms), len(row), i
        if label not in selections or rank < selections[label][0]:
            selections[label] = rank,(i,bg,tail,row,fixed,allowance)
    result = dict(counts=counts,certificates={})
    for label,(_, (i,bg,tail,row,fixed,allowance)) in selections.items():
        raw = projection.independent_row(bg,tail)
        assert raw==row
        entries = []
        for k,c in sorted(raw.items()):
            if k in known:
                entries.append(dict(key=k,coefficient=str(c),value=str(known[k])))
            else:
                width = projection.independent_width(k)
                assert width==powers[k]
                entries.append(dict(key=k,coefficient=str(c),width_exponent=width,
                                    outward_radius=str(projection.rational_radius(width))))
        assert fixed == sum(Q(item["coefficient"])*Q(item["value"]) for item in entries if "value" in item)
        assert allowance == sum(abs(Q(item["coefficient"]))*Q(item["outward_radius"])
                                for item in entries if "outward_radius" in item)
        assert abs(fixed)>allowance
        result["certificates"][label] = dict(sample_index_zero_based=i,background=bg,tail=tail,
                                     fixed_sum=str(fixed),omitted_allowance=str(allowance),
                                     exact_gap=str(abs(fixed)-allowance),terms=entries)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mirrors")
    parser.add_argument("widths")
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    archive = json.loads((EXP/"joint-fourier-all-supported-splits/result.json").read_text())
    shared = {():Q(1), **{(k,tuple(w)):Q(v) for (k,w),v in archive["assignment"]}}
    training,base,_,closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    prior = split.ref.load_assignment(EXP/"six-copy-reflection/assignment.json.gz",base)
    sampled,_,_ = split.collect(base,original,prior)
    _,signs = split.full_model(sampled,closures)
    split_edges,count = expanded.old.box_fit.specifications(shared)
    assert count==126422
    signs.update(k for _,a,b in split_edges for k in (a,b))
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20))
               for k in (3,4)}
    cases = list(search.raw_cases(centers))
    keys,_ = two.keys_and_forms(cases,earlier.keys_for(base,shared,signs,cases))
    assert len(keys)==76547 and len(shared)==897
    sparse = earlier.read_values(EXP/"joint-expanded-split-two-site/assignment.json.gz",keys)
    full = {k:sparse.get(k,Q(0)) for k in [(),*keys]}
    assert all(full[k]==v for k,v in shared.items())
    assert all(sum(c*full[k] for k,c in r.items())==0 for r in training)

    seen = {normal(r) for r in training}
    raw = earlier.verify.old.prior
    fresh = [(i,bg,tail,r) for i,(bg,tail) in enumerate(islice(raw.backgrounds(113007),30000))
             if (r:=raw.relation(bg,tail))]
    rows = [line for line in fresh if normal(line[-1]) not in seen]
    missing = {k for _,_,_,r in rows for k in r if k not in shared}
    powers = projection.read_widths(args.widths,sorted(missing))
    report = dict(training_seed=113006,audit_seed=113007,fresh_occurrences=30000,
                  fresh_nonzero=len(fresh),prior_duplicate_occurrences=len(fresh)-len(rows),
                  distinct_new_rows=len({normal(r) for _,_,_,r in rows}),
                  shared_only=audit(rows,shared,powers),full_assignment=audit(rows,full,powers))
    args.output.write_text(json.dumps(report,indent=2)+"\n")
    print({k:v if "assignment" not in k and k!="shared_only" else v["counts"]
           for k,v in report.items()},flush=True)


if __name__ == "__main__":
    main()
