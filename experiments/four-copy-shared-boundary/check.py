"""Real, site-averaged common boundary Grams, in the swap character basis."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
import numpy as np

HERE=Path(__file__).resolve().parent
OLD=HERE.parent/'three-copy-boundary-swaps'

def module(name,path):
    spec=spec_from_file_location(name,path)
    m=module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

bd=module('previous_boundary',OLD/'check.py')
replay=module('previous_boundary_replay',OLD/'replay.py')
SIZES=[(1,5,5),(2,4,5),(3,3,5),(3,4,4)]


def labels(sizes):
    return tuple(i for i,size in enumerate(sizes) for _ in range(size))


@cache
def site(a,b,swap):
    if a==-1 and b==-1:
        return (1,0) if swap else (0,1)
    r=sorted({0,1,2}-{b})
    if a==-1:
        return (*r[::(-1 if swap else 1)],b)
    l=sorted({0,1,2}-{a})
    p=[0]*4
    p[3]=a
    p[b]=3
    p[r[0]],p[r[1]]=l[swap],l[1-swap]
    return tuple(p)


def kernels(sizes):
    n=sum(sizes[0])
    sets=[(-1,)*n]+[labels(s) for s in sizes]
    table={}
    for i,j in combinations_with_replacement(range(len(sets)),2):
        pairs=list(zip(sets[i],sets[j]))
        k=2+(i>0)+(j>0)
        idx=bd.group(k)[1]
        perm=[(idx[site(a,b,0)],idx[site(a,b,1)]) for a,b in pairs]
        table[i,j]=[bd.reduce_word(k,tuple(sorted(choices[(m>>s)&1] for s,choices in enumerate(perm))))
                    for m in range(1<<n)]
    return table


def controls():
    sizes=[(0,2,2),(1,1,2),(0,1,3)]
    words={tuple([x,y,(x+y)%3,(x+2*y)%3]) for x,y in product(range(3),repeat=2)}
    n=4
    def pack(x,y):
        return sum(v*3**s for s,v in enumerate(x+y))
    def vector(part):
        vec=np.zeros(3**8,dtype=np.int64)
        if part is None:
            for x,y in product(words,repeat=2):
                vec[pack(x,y)]=9
        else:
            for rows in product(words,repeat=3):
                occ=labels(part)
                if tuple(rows[b][s] for s,b in enumerate(occ)) not in words:
                    continue
                left,right=zip(*(tuple(rows[j][s] for j in range(3) if j!=b)
                                 for s,b in enumerate(occ)))
                vec[pack(left,right)]+=1
        return vec
    vectors=list(map(vector,[None,*sizes]))
    masks=[]
    digits=np.array(list(product(range(3),repeat=8)))[:,::-1]
    for m in range(16):
        ix=list(range(8))
        for s in range(4):
            if (m>>s)&1:
                ix[s],ix[s+4]=ix[s+4],ix[s]
        masks.append(digits[:,ix]@(3**np.arange(8)))
    checked=0
    for (i,j),nodes in kernels(sizes).items():
        values=[]
        for swap,(z,e) in enumerate(nodes):
            raw=Q(int(vectors[i]@vectors[j][masks[swap]]),81**2)
            reduced=(bd.four_qutrit_value(*z) if z else Q(1))/3**e
            assert raw==reduced
            values.append(raw)
            checked+=1
    return checked


def compile_model(nodes):
    # Integer coefficients for each unnormalized Fourier entry. The same
    # (terminal, exponent) always contributes the same value for each mask.
    out={}
    for pair,entries in nodes.items():
        symbols=sorted(set(entries))
        ix={t:i for i,t in enumerate(symbols)}
        indicators=np.zeros((len(entries),len(symbols)),dtype=np.int64)
        for m,t in enumerate(entries):
            indicators[m,ix[t]]=1
        out[pair]=symbols,replay.hadamard(indicators)
    return out


def entry_values(model,values,known):
    out={}
    for pair,(symbols,A) in model.items():
        # Use one exact integer transform per column set, avoiding millions
        # of Fraction operations. Mask unknown contributions after cancellation.
        entries=[values.get(z,0)/Q(3**e) for z,e in symbols]
        import math
        den=math.lcm(*(x.denominator for x in entries))
        num=A.astype(object)@np.array([int(den*x) for x in entries],dtype=object)
        missing={}
        for j,(z,e) in enumerate(symbols):
            if z not in known:
                missing.setdefault(z,[]).append((j,e))
        available=np.ones(len(A),dtype=bool)
        for cols in missing.values():
            h=max(e for j,e in cols)
            available &= sum(A[:,j]*3**(h-e) for j,e in cols)==0
        out[pair]=[Q(v,den) if ok else None for v,ok in zip(num,available)]
    return out


def psd(M):
    T=[list(row) for row in M]
    for i in range(len(T)):
        if T[i][i]<0:
            return False
        if not T[i][i]:
            if any(T[i][i+1:]):
                return False
            continue
        for j in range(i+1,len(T)):
            f=T[i][j]/T[i][i]
            if f:
                for k in range(j,len(T)):
                    T[j][k]-=f*T[i][k]
    return True


def assess(entries):
    N=len(entries[0,0])
    count=Counter()
    first=None
    for m in range(N):
        M=[[entries[min(i,j),max(i,j)][m] for j in range(5)] for i in range(5)]
        complete=all(x is not None for row in M for x in row)
        if complete:
            count['complete']+=1
            ok=psd(M)
        else:
            ok=True
            candidates=[s for n in range(1,6) for s in combinations(range(5),n)
                        if all(M[i][j] is not None for i,j in combinations_with_replacement(s,2))]
            for s in reversed(candidates):
                if not psd([[M[i][j] for j in s] for i in s]):
                    ok=False
                    break
        if not ok:
            count['excluded_masks']+=1
            if first is None:
                for n in range(1,6):
                    for s in combinations(range(5),n):
                        A=[[M[i][j] for j in s] for i in s]
                        if all(x is not None for row in A for x in row) and not psd(A):
                            first=dict(mask=m,indices=s,matrix=[list(map(str,row)) for row in A])
                            break
                    if first: break
    return dict(count),first


def incumbent():
    _,_,keys,_=replay.load_six()
    tail=[(k,tuple(w)) for k,w in json.loads((OLD/'joint.json').read_text())['new_coordinates']]
    return set(keys+tail)|{()},replay.ref.load(OLD/'assignment.json.gz',keys+tail)


def main():
    controls_count=controls()
    known,old=incumbent()
    nodes=kernels(SIZES)
    model=compile_model(nodes)
    keys={z for entries in nodes.values() for z,e in entries if z}
    lower={z for z in keys if z[0]<4}
    counts,example=assess(entry_values(model,old,known))
    trials=[]
    for val in [Q(0),Q(1,3**16),Q(1,3**17),Q(1,3**15)]:
        assign={():Q(1),**{k:(old[k] if k in lower else val) for k in keys}}
        fails,eg=assess(entry_values(model,assign,keys|{()}))
        trials.append(dict(value=str(val),counts=fails,example=eg))
        if not fails.get('excluded_masks'): break
    print(json.dumps(dict(sizes=SIZES,coordinate_counts=dict(Counter(k[0] for k in keys)),
                          outside_prior=len(keys-known),controls=controls_count,incumbent=counts,
                          first_failure=example,constant_fourth_trials=trials),indent=2))


if __name__=='__main__':
    main()
