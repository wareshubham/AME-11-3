"""Extend each two-site Bessel bound using triples through one common site."""
import argparse
from collections import Counter
from fractions import Fraction as Q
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


def verify_raw(center, ket_pair, chosen, values, expected):
    from check_examples import reduce_network, site_edges

    k, word = center
    a,b = ket_pair
    perms = list(permutations(range(k)))
    raw = [perms[j] for j in word]
    sets = [(), *((i,) for i in range(11)), *PAIRS, *chosen]
    masks = [sum(1<<i for i in sites) for sites in sets]

    def scalar(network):
        key,e = reduce_network(network)
        key = (key[0],tuple(key[1])) if key else ()
        return values[key]/3**e

    values_on_swaps = []
    for sites in sets:
        network = [tuple(p[b if j==a else a if j==b else j] for j in range(k))
                   if i in sites else p for i,p in enumerate(raw)]
        values_on_swaps.append(scalar(network))
    diagonal = scalar([site_edges(p,a,b,False) for p in raw])
    assert max((s^t).bit_count() for s in masks for t in masks)==5
    matrix = [[Q(1,3**((s^t).bit_count())) for t in masks]+[v]
              for s,v in zip(masks,values_on_swaps)]
    matrix.append(values_on_swaps+[diagonal])
    for j in range(len(masks)):
        pivot = matrix[j][j]
        assert pivot>0
        for i in range(j+1,len(matrix)):
            multiplier = matrix[i][j]/pivot
            if not multiplier:
                continue
            for t in range(i,len(matrix)):
                matrix[i][t] -= multiplier*matrix[j][t]
                matrix[t][i] = matrix[i][t]
    assert matrix[-1][-1]==expected<0
    return str(diagonal)


def audit(cases, groups, values):
    counts = Counter(cuts=0, triple_occurrences=0, available_triples=0,
                     stars=0, nonempty_stars=0, violated_stars=0, violated_cuts=0)
    minimum = None
    best = None
    labels = [(z,pair) for z in dict.fromkeys(nodes[0][0] for _,nodes in cases)
              for pair in combinations(range(z[0]),2)]
    swap = joint.two.joint.audit.exchanged
    for (nodes,d),(center,pair) in zip(groups,labels,strict=True):
        assert nodes[0][0]==center
        norm = search.value(values,d)
        g,*singles = [search.value(values,node) for node in nodes[:12]]
        pairs = {sites:search.value(values,node)
                 for sites,node in zip(PAIRS,nodes[12:],strict=True)}
        base = norm-g*g-Q(9,8)*sum((h-g/3)**2 for h in singles)
        base -= Q(81,64)*sum((h-(singles[i]+singles[j])/3+g/9)**2
                             for (i,j),h in pairs.items())
        assert base>=0
        contributions = {}
        k,word = center
        counts["cuts"] += 1
        for sites in TRIPLES:
            counts["triple_occurrences"] += 1
            node = swap(k,word,sites,*pair)
            if node[0] not in values:
                continue
            counts["available_triples"] += 1
            centered = search.value(values,node)
            centered -= sum(pairs[p] for p in combinations(sites,2))/3
            centered += sum(singles[i] for i in sites)/9-g/27
            contributions[sites] = Q(9,8)**3*centered**2
        cut_bad = False
        for site in range(11):
            star = {t:v for t,v in contributions.items() if site in t}
            counts["stars"] += 1
            counts["nonempty_stars"] += bool(star)
            gap = base-sum(star.values())
            minimum = gap if minimum is None else min(minimum,gap)
            if gap>=0:
                continue
            cut_bad = True
            counts["violated_stars"] += 1
            chosen = []
            residual = base
            for t in sorted(star,key=lambda t:(-star[t],t)):
                chosen.append(t)
                residual -= star[t]
                if residual<0:
                    break
            rank = (len(chosen), center, pair, site)
            if best is None or rank < best[0]:
                best = rank,(center,pair,site,chosen,base,residual)
        counts["violated_cuts"] += cut_bad
    result = dict(counts=counts,minimum_slack=str(minimum))
    if best:
        _,(center,pair,site,chosen,base,residual) = best
        result["certificate"] = dict(center=center,ket_pair=pair,common_site=site,
                                     triple_sites=chosen,two_site_slack=str(base),
                                     residual=str(residual),
                                     raw_diagonal=verify_raw(center,pair,chosen,values,residual))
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
    sparse = earlier.read_values(EXP/"joint-heldout-positivity-lift/assignment.json.gz",keys)
    values = {k:sparse.get(k,Q()) for k in [(),*keys]}
    assert all(values[k]==v for k,v in pins.items())
    raw_cases = list(earlier.verify.records(base,original))
    groups = joint.two.independent.all_pairs(raw_cases)
    report = audit(raw_cases,groups,values)
    args.output.write_text(json.dumps(report,indent=2)+"\n")
    print(report,flush=True)


if __name__ == "__main__":
    main()
