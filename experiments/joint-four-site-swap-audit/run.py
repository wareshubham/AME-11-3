"""Audit the coupled swap Gram through degree four."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from math import comb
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


N = 11
SCALE = 3**5
DENOMINATOR = 10**20
LOWER = [s for k in range(4) for s in combinations(range(N),k)]
QUADS = list(combinations(range(N),4))
SITES = LOWER+QUADS
MASK = {sites:sum(1<<i for i in sites) for sites in SITES}
PURITY = [Q(1,3**min(i,N-i)) for i in range(N+1)]
KERNEL = np.array([int(SCALE*PURITY[i.bit_count()]) for i in range(1<<N)],dtype=np.int64)


def lower_eigenvalue():
    # A vector supported on sets of degree <= 4 has no antipodal pair.
    # Its squared projection onto the even Walsh subspace is half its norm.
    exact = []
    for degree in range(N+1):
        val = sum((-1)**j*comb(degree,j)*comb(N-degree,k)*SCALE*PURITY[j+k]
                  for j in range(degree+1) for k in range(N-degree+1))
        exact.append(val)
    assert exact[1::2]==[0]*6
    assert min(exact[::2])==24
    return min(exact[::2])/(2*SCALE), [str(x/SCALE) for x in exact]


def compare(overlaps, diagonal, lower):
    sites = tuple(s for s in SITES if s in overlaps)
    masks = np.array([MASK[s] for s in sites],dtype=np.int64)
    gram = KERNEL[masks[:,None]^masks[None,:]]
    r = [overlaps[s] for s in sites]
    vector = np.linalg.solve(gram.astype(float)/SCALE,np.array([float(v) for v in r]))
    integers = [int(round(float(x)*DENOMINATOR)) for x in vector]
    if SCALE*sum(map(abs,integers)) < 2**63:
        product = gram @ np.array(integers,dtype=np.int64)
    else:
        product = gram.astype(object) @ np.array(integers,dtype=object)
    w = [Q(n,DENOMINATOR) for n in integers]
    mw = [Q(int(x),SCALE*DENOMINATOR) for x in product]
    value = sum(v*(2*x-y) for v,x,y in zip(w,r,mw,strict=True))
    error = sum((x-y)**2 for x,y in zip(r,mw,strict=True))/lower
    upper = diagonal-value
    return upper-error,upper,sites,integers


def verify_raw(center,pair,sites,weights,values,expected):
    from check_examples import reduce_network,site_edges

    k,word = center
    a,b = pair
    perms = list(permutations(range(k)))
    network = [perms[j] for j in word]

    def value(matchings):
        key,e = reduce_network(matchings)
        key = (key[0],tuple(key[1])) if key else ()
        return values[key]/3**e

    linear = Q(0)
    for selection,w in zip(sites,weights,strict=True):
        swapped = [tuple(p[b if j==a else a if j==b else j] for j in range(k))
                   if i in selection else p for i,p in enumerate(network)]
        linear += w*value(swapped)
    diagonal = value([site_edges(p,a,b,False) for p in network])
    quadratic = sum(a*b*3**(5-min((s^t).bit_count(),11-(s^t).bit_count()))
                    for s,a in zip(map(MASK.get,sites),weights,strict=True)
                    for t,b in zip(map(MASK.get,sites),weights,strict=True))
    gap = diagonal-2*linear/DENOMINATOR+Q(quadratic,SCALE*DENOMINATOR**2)
    assert gap==expected<0
    return str(diagonal)


def audit(cases,groups,values):
    lower,spectrum = lower_eigenvalue()
    labels = [(z,pair) for z in dict.fromkeys(nodes[0][0] for _,nodes in cases)
              for pair in combinations(range(z[0]),2)]
    swap = joint.two.joint.audit.exchanged
    counts = Counter(cuts=0, certified_pass=0, certified_violation=0, undetermined=0,
                     available_four_site_occurrences=0, four_site_occurrences=0)
    best = None
    for (nodes,d),(center,pair) in zip(groups,labels,strict=True):
        assert nodes[0][0]==center
        overlaps = {s:search.value(values,node) for s,node in zip(LOWER[:67],nodes,strict=True)}
        for sites in LOWER[67:]+QUADS:
            key,e = swap(center[0],center[1],sites,*pair)
            if len(sites)==4:
                counts["four_site_occurrences"] += 1
                if key not in values:
                    continue
                counts["available_four_site_occurrences"] += 1
            overlaps[sites] = search.value(values,(key,e))
        low,high,sites,weights = compare(overlaps,search.value(values,d),lower)
        counts["cuts"] += 1
        if high<0:
            counts["certified_violation"] += 1
            rank = (len(sites),center,pair)
            if best is None or rank<best[0]:
                best = rank,(center,pair,sites,weights,high)
        else:
            counts["certified_pass" if low>=0 else "undetermined"] += 1
    result = dict(counts=counts,walsh_eigenvalues_by_weight=spectrum,
                  exact_eigenvalue_lower_bound=str(lower))
    if best is not None:
        _,(center,pair,sites,weights,high) = best
        diagonal = verify_raw(center,pair,sites,weights,values,high)
        result["certificate"] = dict(center=center,ket_pair=pair,sites=sites,
                                     weight_numerators=weights,weight_denominator=DENOMINATOR,
                                     diagonal=diagonal,raw_quadratic_gap=str(high))
    return result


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
    spec = spec_from_file_location("triples", EXP/"joint-all-triple-overlap-lift/run.py")
    triples = module_from_spec(spec)
    spec.loader.exec_module(triples)
    raw_cases = list(earlier.verify.records(base,original))
    groups = joint.two.independent.all_pairs(raw_cases)
    panels = triples.coupled_groups(raw_cases,groups)
    keys = sorted((set(keys) | {k for _,diagrams in panels for k,_ in diagrams.values()})-{()})
    assert len(keys)==144293
    sparse = earlier.read_values(EXP/"joint-all-triple-overlap-lift/assignment.json.gz",keys)
    values = {k:sparse.get(k,Q()) for k in [(),*keys]}
    assert all(values[k]==v for k,v in pins.items())
    report = audit(raw_cases,groups,values)
    args.output.write_text(json.dumps(report,indent=2)+"\n")
    print(report["counts"],flush=True)


if __name__ == "__main__":
    main()
