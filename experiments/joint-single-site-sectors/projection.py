"""Bessel inequality for one joint set of twelve boundary vectors."""
from collections import Counter
from fractions import Fraction as Q
from itertools import batched
import json
from pathlib import Path
import sys
import search_joint as sj


def cuts(cases):
    for block in batched(cases,11):
        assert len(block)==11
        k=block[0][0]
        g,_,d,_=block[0][1]
        assert all((j,r[0],r[2])==(k,g,d) for j,r in block)
        yield k,g,[r[1] for j,r in block],d


def gap(v,g,hs,d):
    a=sj.value(v,g)
    terms=[sj.value(v,h)-a/3 for h in hs]
    return sj.value(v,d)-a*a-Q(9,8)*sum(t*t for t in terms)


def audit(groups,v):
    bad=Counter()
    min_gap={}
    for k,g,h,d in groups:
        delta=gap(v,g,h,d)
        if delta<0: bad[k]+=1
        min_gap[k]=min(min_gap.get(k,delta),delta)
    return dict(failures=dict(bad),minimum={k:str(v) for k,v in min_gap.items()})


def main():
    keys,centers=sj.twist.original_keys_and_centers(sj.SHARED.parent/'six-copy-order-bounds/assignment.json.gz')
    order=sj.twist.extended_keys(keys,centers)
    tail=json.loads((sj.SHARED.parent/'three-copy-boundary-swaps/joint.json').read_text())['new_coordinates']
    order.extend((k,tuple(w)) for k,w in tail)
    fourier={(k,tuple(w)) for (k,w),v in json.loads((sj.SHARED/'fit.json').read_text())['assignment']}
    order+=sorted(fourier-set(order))
    cases=list(sj.raw_cases({k:centers[k] for k in (3,4)}))
    order+=sorted({z for k,nodes in cases for z,e in nodes if z}-set(order))
    values=sj.split.ref.load_assignment(Path(sys.argv[1]),order)
    groups=list(cuts(cases))
    out=audit(groups,values)
    print(json.dumps(dict(cuts=len(groups),**out),indent=2))


if __name__=='__main__': main()
