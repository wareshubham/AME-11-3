"""Match the fixed erasure section to the full sampled two-site projections."""
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, islice
from pathlib import Path
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
SPECTRAL = EXP/"six-copy-spectral-moments"
sys.path.insert(0, str(SPECTRAL))


def module(path, name):
    spec = spec_from_file_location(name,path)
    obj = module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


earlier = module(EXP/"free-erasure-reflection-lift/run.py","earlier_reflection")
joint = module(SPECTRAL/"joint.py","joint_search")
independent = module(SPECTRAL/"verify.py","two_site_replay")
search = earlier.search


def keys_and_forms(cases,base):
    groups = []
    touched = set()
    offsets = range(0,len(cases),11)
    split_pairs = [(key,ab) for key in dict.fromkeys(nodes[0][0] for _,nodes in cases)
                   for ab in combinations(range(key[0]),2)]
    for offset,(key,ab) in zip(offsets,split_pairs,strict=True):
        block = cases[offset:offset+11]
        g,_,d,_ = block[0][1]
        assert g[0] == key
        singles = [nodes[1] for _,nodes in block]
        k,w = key
        pairs = [joint.audit.exchanged(k,w,ij,*ab) for ij in combinations(range(11),2)]
        groups.append((d,joint.centered_forms(g,singles,pairs)))
        touched.update(term for term,_ in pairs if term)
    return sorted(set(base)|touched),groups


def audit_old(values,groups,known):
    counts = Counter(complete=0,violations=0,complete_violations=0,omitted_forms=0)
    for diagonal,entries in groups:
        relevant = [(item,w) for item,w in entries if all(k in known for k,_ in item)]
        complete = len(relevant)==len(entries)
        counts["complete"] += complete
        counts["omitted_forms"] += len(entries)-len(relevant)
        bad = evaluate(values,diagonal,relevant)<0
        counts["violations"] += bad
        counts["complete_violations"] += complete and bad
    return dict(counts)


def evaluate(values,diagonal,entries):
    return search.value(values,diagonal)-sum(
        w*sum(c*values.get(k,0) for k,c in form)**2 for form,w in entries
    )


def replay(widths,pins,witness):
    verifier = earlier.verify
    rows,base,core,records = verifier.old.load_six()
    original = verifier.old.ref.load(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    cases = list(verifier.records(base,original))
    previous = earlier.keys_for(base,pins,core,cases)
    raw_groups = independent.all_pairs(cases)
    keys = sorted(set(previous)|{k for nodes,_ in raw_groups for k,_ in nodes if k})
    values = earlier.read_values(witness,keys)
    assert all(values.get(k,0)==v for k,v in pins.items())
    result = verifier.old.verify_six(rows,base,keys,records,values,widths)
    assert not earlier.direct_swap(cases,values)
    assert len(cases)==1980 and len(raw_groups)==180
    minima = independent.exact_projections(raw_groups,values)
    result.update(pins=len(pins)-1,signed_sector_determinants=3960,projection_grams=180,
                  two_site_terms=55*180,minimum_projection_slacks=minima)
    return result


def baseline_replay(pins):
    verifier = earlier.verify
    _,base,core,_ = verifier.old.load_six()
    original = verifier.old.ref.load(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    cases = list(verifier.records(base,original))
    order = earlier.keys_for(base,pins,core,cases)
    values = earlier.read_values(EXP/"free-erasure-reflection-lift/assignment.json.gz",order)
    known = set(order)|{()}
    pairs = list(combinations(range(11),2))
    counts = Counter(complete=0,violations=0,complete_violations=0,unknown_pair_occurrences=0)
    diagnostic = None
    groups = independent.all_pairs(cases)
    centers = list(dict.fromkeys(nodes[0][0] for _,nodes in cases))
    labels = [(key,ab) for key in centers for ab in combinations(range(key[0]),2)]
    for (nodes,diagonal),(key,ab) in zip(groups,labels,strict=True):
        assert key == nodes[0][0]
        g = search.value(values,nodes[0])
        singles = [search.value(values,s) for s in nodes[1:12]]
        observed = []
        explained = g*g + Q(9,8)*sum((h-g/3)**2 for h in singles)
        for (i,j),node in zip(pairs,nodes[12:],strict=True):
            if node[0] not in known:
                continue
            observed.append((i,j))
            mixed = search.value(values,node)
            explained += Q(81,64)*(mixed-(singles[i]+singles[j])/3+g/9)**2
        complete = len(observed)==55
        counts["complete"] += complete
        counts["unknown_pair_occurrences"] += 55-len(observed)
        slack = search.value(values,diagonal)-explained
        counts["violations"] += slack<0
        counts["complete_violations"] += complete and slack<0
        if slack<0 and diagnostic is None:
            diagnostic = dict(center=key,ket_pair=ab,slack=str(slack),available_pairs=len(observed))
            check = module(EXP/"two-site-centered-boundary/audit.py","raw_gram_control")
            assert check.verify_example(diagnostic,observed,values)
    assert diagnostic is not None
    return dict(counts=counts,example=diagnostic)


def execute(args,pins):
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
    assert len(prevkeys)==64656
    keys,groups = keys_and_forms(cases,prevkeys)
    known = set(prevkeys)|{()}
    old = earlier.read_values(EXP/"free-erasure-reflection-lift/assignment.json.gz",prevkeys)
    assert all(old.get(k,0)==v for k,v in pins.items())
    exp = earlier.projection.read_widths(args.widths,keys)
    constraints = []
    buffer = Q(1,200)
    audit = audit_old(old,groups,known)
    joint.propose(old,groups,constraints,buffer)
    report = dict(seed=113006,pins=len(pins)-1,coordinates=len(keys),
                  additional_coordinates=len(keys)-len(prevkeys),baseline=audit,
                  initial_cuts=len(constraints),attempts=[])
    args.result.write_text(json.dumps(report,indent=2)+"\n")
    print(report,flush=True)
    anchor_keys = {k for _,entries in groups for form,_ in entries for k,c in form if k}
    for i in range(6):
        anchor = i == 0
        solution,info = search.solve("secants",rows,cones,signs,keys,exp,old,set(pins)-{()},
                                     {},unique,constraints,anchor,anchor_keys)
        info["anchor"] = anchor
        report["attempts"].append(info)
        if solution is not None:
            before = len(constraints)
            failed,worst = joint.propose(solution,groups,constraints,buffer)
            info.update(failed_projections=failed,worst_projection_slack=worst,
                        added_cuts=len(constraints)-before)
            old = solution
        args.result.write_text(json.dumps(report,indent=2)+"\n")
        print(info,flush=True)
        if solution is None:
            if anchor:
                continue
            break
        if failed:
            continue
        assert all(solution.get(k,0)==v for k,v in pins.items())
        assert all(evaluate(solution,diagonal,entries)>=0 for diagonal,entries in groups)
        search.lift.save(args.witness,keys,solution)
        report["replay"] = replay(args.widths,pins,args.witness)
        report["exact_lift"] = True
        args.result.write_text(json.dumps(report,indent=2)+"\n")
        print(report["replay"],flush=True)
        break


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mirrors")
    parser.add_argument("widths")
    parser.add_argument("result",type=Path)
    parser.add_argument("witness",type=Path)
    parser.add_argument("--verify",action="store_true")
    parser.add_argument("--verify-baseline",action="store_true")
    args = parser.parse_args()
    pins = earlier.projection.load(EXP/"free-erasure-grams/result.json")
    if args.verify_baseline:
        report = json.loads(args.result.read_text())
        exact = baseline_replay(pins)
        counts = exact["counts"]
        assert all(counts[k] == report["baseline"][k]
                   for k in ("complete","violations","complete_violations"))
        report["baseline_replay"] = exact
        args.result.write_text(json.dumps(report,indent=2)+"\n")
        print(exact,flush=True)
    elif args.verify:
        exact = replay(args.widths,pins,args.witness)
        assert json.loads(json.dumps(exact)) == json.loads(args.result.read_text())["replay"]
        print(exact,flush=True)
    else:
        execute(args,pins)


if __name__ == "__main__":
    main()
