"""Audit positivity conditions from new centers in the second row sample."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]


def load(name,path):
    spec = spec_from_file_location(name,EXP/path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


joint = load("joint", "joint-heldout-full-sampled-positivity/run.py")
audit = load("split_audit", "joint-fourier-pinned-split-audit/run.py")
earlier, split = joint.earlier, joint.split
raw = earlier.verify.old


def split_audit(records, values, powers):
    counts = Counter(tests=0, fully_specified=0, known_negative_diagonal_occurrences=0,
                     complete_failures=0, incomplete_failures=0)
    examples = {}
    for z,mask,left,right in records:
        complete = left[0] in values and right[0] in values
        counts["tests"] += 1
        counts["fully_specified"] += complete
        a,b = (audit.diagram_bound(diagram,values,powers) for diagram in (left,right))
        counts["known_negative_diagonal_occurrences"] += (a<0)+(b<0)
        kind = "negative_diagonal" if min(a,b)<0 else "negative_determinant_upper_bound"
        gap = min(a,b) if min(a,b)<0 else a*b-values[z]**2
        if gap < 0:
            counts["complete_failures" if complete else "incomplete_failures"] += 1
            label = ("complete_" if complete else "incomplete_")+kind
            rank = z[0], mask.bit_count(), z, mask
            if label not in examples or rank < examples[label][0]:
                examples[label] = rank,(z,mask,left,right,kind,gap)
    return dict(counts=counts, certificates={k:audit.replay_example(v,values,powers)
                                             for k,(_,v) in examples.items()})


def reflection_audit(cuts, values):
    counts = Counter(square_tests=len(cuts), square_failures=0, closure_tests=0,
                     available_closures=0, closure_failures=0)
    examples = {}
    for key,cut in sorted(cuts.items()):
        diagonal = values[key]
        if diagonal < 0:
            counts["square_failures"] += 1
            if "negative_square" not in examples:
                assert tuple(raw.ref.find_cut(key))==tuple(cut)
                examples["negative_square"] = dict(key=key,cut=cut,value=str(diagonal))
        for z,e,n in split.ref.closures(key,cut):
            counts["closure_tests"] += 1
            if z not in values:
                continue
            counts["available_closures"] += 1
            determinant = diagonal-Q(3)**(-2*e-n)*values[z]**2
            if determinant < 0:
                counts["closure_failures"] += 1
                if "negative_closure" not in examples:
                    raw_cut = raw.ref.find_cut(key)
                    assert tuple(raw_cut)==tuple(cut)
                    assert (z,e,n) in raw.ref.closure_terms(key,raw_cut)
                    examples["negative_closure"] = dict(key=key,cut=cut,center=z,
                        splice=e,identity_pairs=n,value=str(diagonal),
                        center_value=str(values[z]),residual=str(determinant))
    return dict(counts=counts,certificates=examples)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("output",type=Path)
    args = p.parse_args()
    archive = json.loads((EXP/"joint-fourier-all-supported-splits/result.json").read_text())
    pins = {(): Q(1), **{(k,tuple(w)):Q(v) for (k,w),v in archive["assignment"]}}
    _,base,_,closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    prior = split.ref.load_assignment(EXP/"six-copy-reflection/assignment.json.gz",base)
    old_splits,_,_ = split.collect(base,original,prior)
    _,signs = split.full_model(old_splits,closures)
    shared_splits,count = joint.old.box_fit.specifications(pins)
    assert count==126422
    signs.update(k for _,a,b in shared_splits for k in (a,b))
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20))
               for k in (3,4)}
    cases = list(joint.search.raw_cases(centers))
    earlier_keys,_ = joint.two.keys_and_forms(cases,earlier.keys_for(base,pins,signs,cases))
    assert len(earlier_keys)==76547
    fresh = {k for bg,tail in islice(joint.heldout.core.backgrounds(113007),30000)
             if (row:=joint.heldout.core.relation(bg,tail)) for k in row if k}
    keys = sorted(set(earlier_keys)|fresh)
    assert len(keys)==143972
    sparse = earlier.read_values(EXP/"joint-heldout-full-sampled-positivity/assignment.json.gz",keys)
    values = {k:sparse.get(k,Q(0)) for k in [(),*keys]}
    assert all(values[k]==v for k,v in pins.items())
    new = sorted(fresh-set(base)-pins.keys())
    chosen = [z for k in (3,4,5,6) for z in islice((j for j in new if j[0]==k),20)]
    assert chosen
    distinct = {}
    duplicate_occurrences = 0
    for z in chosen:
        for mask,l,r in split.splits(z):
            edge = (z,*sorted((l[0],r[0])))
            h = l[1]+r[1]
            if h<=max(old_splits.get(edge,-1),shared_splits.get(edge,-1)):
                duplicate_occurrences += 1
                continue
            distinct.setdefault((edge,h),(z,mask,l,r))
    missing = {k for _,_,l,r in distinct.values() for k,_ in (l,r) if k not in values}
    powers = earlier.projection.read_widths(args.widths,sorted(missing))
    cuts = split.ref.mirrors(args.mirrors,new)
    report = dict(seeds=[113006,113007], new_terminal_keys=len(new),
                  chosen_split_centers=chosen, chosen_by_copy_class=dict(Counter(k for k,_ in chosen)),
                  duplicate_split_occurrences=duplicate_occurrences,
                  distinct_new_split_tests=len(distinct), missing_split_diagonals=len(missing),
                  splits=split_audit(distinct.values(),values,powers),
                  reflections=reflection_audit(cuts,values))
    args.output.write_text(json.dumps(report,indent=2)+"\n")
    print(dict(new_terminal_keys=len(new),distinct_new_split_tests=len(distinct),
               splits=report["splits"]["counts"],reflections=report["reflections"]["counts"]),
          flush=True)


if __name__ == "__main__":
    main()
