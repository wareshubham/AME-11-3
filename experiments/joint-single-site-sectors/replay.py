"""Rebuild all exchanged and doubled matchings and verify the joint certificate."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
import gzip
from importlib.util import module_from_spec,spec_from_file_location
from itertools import batched,combinations,islice,permutations
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import numpy as np

HERE=Path(__file__).resolve().parent
SHARED=HERE.parent/'four-copy-shared-boundary'
THREE=HERE.parent/'three-copy-boundary-swaps'
SWAP=HERE.parent/'six-copy-swap-resolved'


def load_module(name,path):
    spec=spec_from_file_location(name,path)
    m=module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


old=load_module('three_copy_replay',THREE/'replay.py')
wiring=load_module('sector_diagnostics',SWAP/'check_examples.py')


@cache
def group(k):
    ps=list(permutations(range(k)))
    return ps,{p:i for i,p in enumerate(ps)}


@cache
def conjugations(k):
    ps,number=group(k)
    inverse=[tuple(p.index(j) for j in range(k)) for p in ps]
    orbit=np.array([[number[tuple(inv_r[p[j]] for j in r)] for p in ps]
                    for r,inv_r in zip(ps,inverse)],dtype=np.int16)
    return inverse,np.array([number[v] for v in inverse]),orbit


@cache
def canonical(net):
    k=len(net[0])
    ps,number=group(k)
    inverse,inverse_idx,orbit=conjugations(k)
    counts=Counter(net)
    best=None
    for anchor,n in counts.items():
        if n!=max(counts.values()): continue
        inv=inverse[number[anchor]]
        ids=[number[tuple(inv[j] for j in p)] for p in net]
        for seq in (ids,inverse_idx[ids]):
            relabel=np.sort(orbit[:,seq],axis=1)
            candidate=tuple(map(int,relabel[np.lexsort(relabel.T[::-1])[0]]))
            if best is None or candidate<best: best=candidate
    return k,best


@cache
def reduce(net):
    k=len(net[0])
    if not k: return (),0
    for a in reversed(range(k)):
        for b in reversed(range(k)):
            count=sum(p[a]==b for p in net)
            if count<6: continue
            short=[]
            for p in net:
                dest=[p[a] if x==b else x for j,x in enumerate(p) if j!=a]
                short.append(tuple(x-(x>b) for x in dest))
            key,e=reduce(tuple(sorted(short)))
            return key,e+len(net)-count
    return canonical(net),0


@cache
def site(p,x,y,swap):
    return wiring.site_edges(p,x,y,swap)


def records(base,original):
    for k in (3,4):
        ps,number=group(k)
        for key in islice((z for z in base if z[0]==k and original.get(z,0)),20):
            word=[ps[i] for i in key[1]]
            for a,b in combinations(range(k),2):
                plain=[site(p,a,b,False) for p in word]
                d=reduce(tuple(sorted(plain)))
                for j,p in enumerate(word):
                    twist=plain.copy()
                    twist[j]=site(p,a,b,True)
                    changed=word.copy()
                    v=list(p)
                    v[a],v[b]=v[b],v[a]
                    changed[j]=tuple(v)
                    yield k,((key,0),reduce(tuple(sorted(changed))),d,reduce(tuple(sorted(twist))))


def collective(cases,values):
    # Eliminate the fixed mask Gram directly, keeping the complementary
    # vector in the final row. The masks are empty, then the 11 singletons.
    masks=[0]+[1<<j for j in range(11)]
    counts=Counter()
    minima={}
    for chunk in batched(cases,11):
        k=chunk[0][0]
        g,_,d,_=chunk[0][1]
        assert all(z[0]==g and z[2]==d for _,z in chunk)
        nodes=[g]+[z[1] for _,z in chunk]
        v=[values.get(t,0)/Q(3**e) for t,e in nodes]
        K=[[Q(1,3**((a^b).bit_count())) for b in masks]+[v[i]] for i,a in enumerate(masks)]
        K.append(v+[values.get(d[0],0)/Q(3**d[1])])
        for i in range(len(masks)):
            assert K[i][i]>0
            for j in range(i+1,len(K)):
                f=K[j][i]/K[i][i]
                for h in range(i+1,len(K)):
                    K[j][h]-=f*K[i][h]
        slack=K[-1][-1]
        if slack<0: counts[k]+=1
        minima[k]=min(slack,minima.get(k,slack))
    return dict(cuts=len(cases)//11,failures=dict(counts),minimum={str(k):str(x) for k,x in minima.items()})


def main():
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('widths')
    parser.add_argument('--collective',action='store_true')
    args=parser.parse_args()
    rows,base,first_order,unused=old.load_six()
    prior_order=first_order+[(k,tuple(w)) for k,w in json.loads((THREE/'joint.json').read_text())['new_coordinates']]
    shared={(k,tuple(w)) for (k,w),val in json.loads((SHARED/'fit.json').read_text())['assignment']}
    prior_order+=sorted(shared-set(prior_order))
    assert len(prior_order)==64947
    orig=old.ref.load(HERE.parent/'six-copy-order-bounds/assignment.json.gz',base)
    cases=list(records(base,orig))
    new=sorted({key for k,diags in cases for key,e in diags if key}-set(prior_order))
    order=prior_order+new
    v=old.ref.load(HERE/('collective-assignment.json.gz' if args.collective else 'assignment.json.gz'),order)
    prior=old.ref.load(SHARED/'assignment.json.gz',prior_order)
    def audit(values,known):
        counts={k:Counter() for k in (3,4)}
        for k,nodes in cases:
            if any(key and key not in known for key,e in nodes): continue
            counts[k]['complete']+=1
            g,h,d,t=[values.get(key,0)/Q(3**e) for key,e in nodes]
            for s in (1,-1):
                gap=(d+s*t)-(g+s*h)**2/(1+Q(s,3))
                if gap<0: counts[k][str(s)]+=1
        return counts
    before=audit(prior,set(prior_order))
    after=audit(v,set(order))
    assert before[3]=={'complete':660}
    assert before[4]=={'complete':959,'-1':114,'1':12}
    assert after[3]=={'complete':660} and after[4]=={'complete':1320}
    block=collective(cases,v)
    if args.collective:
        assert not block['failures']
    else:
        assert block==dict(cuts=180,minimum=json.loads((HERE/'first-projection.json').read_text())['minimum'],
                           failures={4:8})
    assert all(v.get(k,0)==prior.get(k,0) for k in shared)
    data=''.join(' '.join(map(str,(k,len(w),*w)))+'\n' for k,w in new)
    proc=subprocess.run([args.widths],input=data,text=True,capture_output=True,check=True)
    exponents=list(map(int,proc.stdout.splitlines()))
    assert all(v.get(k,0)**2*3**e<=1 for k,e in zip(new,exponents,strict=True))
    with tempfile.TemporaryDirectory() as temp:
        path=Path(temp)/'restricted.json.gz'
        with gzip.open(path,'wt') as f:
            json.dump([(i,str(v[k])) for i,k in enumerate(prior_order) if v.get(k,0)],f)
        p=subprocess.run([sys.executable,'-B',str(SHARED/'replay.py'),args.widths,'--joint',str(path)],
                         text=True,capture_output=True,check=True)
        previous=json.loads(p.stdout)
    print(json.dumps(dict(before=before,after=after,sector_determinants=3960,collective=block,new_radii=len(new),
                          total_coordinates=len(order),earlier=previous),indent=2))


if __name__=='__main__': main()
