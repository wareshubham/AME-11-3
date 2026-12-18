"""Audit the coupled Gram of all available triple overlaps."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
import numpy as np
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, islice, permutations
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("joint", EXP / "joint-heldout-positivity-lift/run.py")
joint = module_from_spec(spec)
spec.loader.exec_module(joint)
earlier, split, search = joint.earlier, joint.split, joint.search

PAIRS = list(combinations(range(11), 2))
TRIPLES = list(combinations(range(11), 3))


def subsets(sites):
    return (part for size in range(len(sites)+1) for part in combinations(sites,size))


def centered(overlaps, sites):
    return sum(Q(-1,3)**(len(sites)-len(part))*overlaps[part] for part in subsets(sites))


LOWER = [(), *((i,) for i in range(11)), *PAIRS]
MASKS = {t:sum(1<<i for i in t) for t in TRIPLES}
DENOMINATOR = 10**22


@cache
def kernel(triples):
    adj = np.array([[int(not MASKS[t]&MASKS[u]) for u in triples] for t in triples],
                   dtype=np.int64).reshape((len(triples),len(triples)))
    degree = int(max((sum(row) for row in adj),default=0))
    assert degree<=56
    return adj, (512*np.eye(len(triples))+2*adj)/729, Q(512-2*degree,729)


def test_projection(overlaps, diagonal):
    triples = tuple(t for t in TRIPLES if t in overlaps)
    adj,quotient,least = kernel(triples)
    residuals = [centered(overlaps,t) for t in triples]
    numerical = np.linalg.solve(quotient,np.array([float(r) for r in residuals]))
    integers = [int(round(float(x)*DENOMINATOR)) for x in numerical]
    weighted = adj.astype(object) @ np.array(integers,dtype=object)
    vector = [Q(w,DENOMINATOR) for w in integers]
    product = [Q(512*w+2*x,729*DENOMINATOR) for w,x in zip(integers,weighted,strict=True)]
    lower_cost = sum(Q(9,8)**len(t)*centered(overlaps,t)**2 for t in LOWER)
    witness = sum(w*(2*r-y) for w,r,y in zip(vector,residuals,product,strict=True))
    error = sum((r-y)**2 for r,y in zip(residuals,product,strict=True))/least
    upper_gap = diagonal-lower_cost-witness
    return upper_gap-error,upper_gap,triples,integers


def verify_raw(center,pair,triples,integers,values,expected):
    from check_examples import reduce_network,site_edges

    k,word = center
    a,b = pair
    perms = list(permutations(range(k)))
    network = [perms[j] for j in word]

    def scalar(sites):
        swapped = [tuple(p[b if j==a else a if j==b else j] for j in range(k))
                   if i in sites else p for i,p in enumerate(network)]
        key,e = reduce_network(swapped)
        key = (key[0],tuple(key[1])) if key else ()
        return values[key]/3**e

    sets = LOWER+list(triples)
    overlaps = {sites:scalar(sites) for sites in sets}
    weights = {sites:Q(9,8)**len(sites)*centered(overlaps,sites) for sites in LOWER}
    weights.update((t,Q(w,DENOMINATOR)) for t,w in zip(triples,integers,strict=True))
    raw = Counter()
    for sites,w in weights.items():
        for part in subsets(sites):
            raw[part] += Q(-1,3)**(len(sites)-len(part))*w
    diagonal,e = reduce_network([site_edges(p,a,b,False) for p in network])
    diagonal = (diagonal[0],tuple(diagonal[1])) if diagonal else ()
    norm = values[diagonal]/3**e
    entries = [(sum(1<<i for i in t),w) for t,w in raw.items() if w]
    quadratic = sum(a*b/Q(3)**min((i^j).bit_count(),11-(i^j).bit_count())
                    for i,a in entries for j,b in entries)
    residual = norm-2*sum(w*overlaps[t] for t,w in raw.items())+quadratic
    assert residual==expected<0
    return str(norm)


def audit(cases,groups,values):
    labels = [(z,pair) for z in dict.fromkeys(nodes[0][0] for _,nodes in cases)
              for pair in combinations(range(z[0]),2)]
    swap = joint.two.joint.audit.exchanged
    counts = Counter(cuts=0,available_triple_occurrences=0,certified_pass=0,
                     certified_violation=0,undetermined=0)
    best = None
    for (nodes,d),(center,pair) in zip(groups,labels,strict=True):
        assert nodes[0][0]==center
        overlaps = {sites:search.value(values,node) for sites,node in zip(LOWER,nodes,strict=True)}
        for sites in TRIPLES:
            node = swap(center[0],center[1],sites,*pair)
            if node[0] in values:
                overlaps[sites] = search.value(values,node)
        least,gap,triples,integers = test_projection(overlaps,search.value(values,d))
        counts["cuts"] += 1
        counts["available_triple_occurrences"] += len(triples)
        if gap<0:
            counts["certified_violation"] += 1
            item = (len(triples),center,pair)
            if best is None or item<best[0]:
                best = item,(center,pair,triples,integers,gap)
        else:
            counts["certified_pass" if least>=0 else "undetermined"] += 1
    assert counts["available_triple_occurrences"]==27546
    report = dict(counts=counts)
    if best:
        _,(center,pair,triples,integers,gap)=best
        diagonal = verify_raw(center,pair,triples,integers,values,gap)
        report["certificate"] = dict(center=center,ket_pair=pair,triples=triples,
                                     triple_weight_numerators=integers,
                                     triple_weight_denominator=DENOMINATOR,
                                     diagonal=diagonal,raw_quadratic_gap=str(gap))
    return report


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("output",type=Path)
    args = p.parse_args()
    archive = json.loads((EXP/"joint-fourier-all-supported-splits/result.json").read_text())
    pins = {():Q(1), **{(k,tuple(w)):Q(v) for (k,w),v in archive["assignment"]}}
    _,base,_,closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    prior = split.ref.load_assignment(EXP/"six-copy-reflection/assignment.json.gz",base)
    ordinary,_,_ = split.collect(base,original,prior)
    _,signs = split.full_model(ordinary,closures)
    expanded,count = joint.old.box_fit.specifications(pins)
    assert count==126422
    signs.update(k for _,a,b in expanded for k in (a,b))
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20))
               for k in (3,4)}
    cases = list(search.raw_cases(centers))
    anchor_keys,_ = joint.two.keys_and_forms(cases,earlier.keys_for(base,pins,signs,cases))
    assert len(anchor_keys)==76547
    fresh = {k for bg,tail in islice(joint.heldout.core.backgrounds(113007),30000)
             if (row:=joint.heldout.core.relation(bg,tail)) for k in row if k}
    prior_keys = set(anchor_keys)|fresh
    assert len(prior_keys)==143972
    fresh_splits,fresh_closures = joint.additional_constraints(fresh,base,pins,ordinary,
                                                               expanded,args.mirrors)
    cones,new_signs = split.full_model({},fresh_closures)
    new_keys = new_signs | {k for edge in cones for k in edge}
    new_keys.update(k for edge,_ in fresh_splits for k in edge)
    keys = sorted((prior_keys | new_keys)-{()})
    assert len(keys)==144214
    sparse = earlier.read_values(EXP/"joint-three-site-buffered-lift/assignment.json.gz",keys)
    values = {k:sparse.get(k,Q()) for k in [(),*keys]}
    assert all(values[k]==v for k,v in pins.items())
    raw_cases = list(earlier.verify.records(base,original))
    groups = joint.two.independent.all_pairs(raw_cases)
    report = audit(raw_cases,groups,values)
    args.output.write_text(json.dumps(report,indent=2)+"\n")
    print(report["counts"],flush=True)


if __name__ == "__main__":
    main()
