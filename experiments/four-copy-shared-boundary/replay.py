"""Solver-free gluing, character sums, principal minors and dual verification."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import comb, lcm, prod
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
SIZES=[(1,5,5),(2,4,5),(3,3,5),(3,4,4)]
PARTS=[(-1,)*11]+[tuple(i for i,n in enumerate(s) for _ in range(n)) for s in SIZES]


@cache
def group(k):
    return list(permutations(range(k)))


@cache
def canon_maps(k):
    p=group(k)
    ix={v:i for i,v in enumerate(p)}
    maps=[]
    for left,right in product(p,repeat=2):
        images=[tuple(left[q[right[i]]] for i in range(k)) for q in p]
        for invert in (False,True):
            maps.append(tuple(ix[tuple(q.index(i) for i in range(k)) if invert else q] for q in images))
    return maps


@cache
def contract(net):
    k=len(net[0])
    if not k: return (),0
    for i in reversed(range(k)):
        for j in reversed(range(k)):
            count=sum(p[i]==j for p in net)
            if count<6: continue
            small=tuple(sorted(tuple(d-(d>j) for h,b in enumerate(p) if h!=i
                                     for d in [p[i] if b==j else b]) for p in net))
            z,e=contract(small)
            return z,e+11-count
    w=tuple(group(k).index(p) for p in net)
    freq=Counter(w)
    common=max(freq.values())
    anchors={j for j,n in freq.items() if n==common}
    return (k,min(tuple(sorted(mapping[p] for p in w)) for mapping in canon_maps(k)
                  if any(mapping[j]==0 for j in anchors))),0


@cache
def glue(a,b,swap):
    # Enumerate inner/outer vertices separately on the conjugate and original sides.
    left=list(range(2 if a<0 else 3))
    right=list(range(2 if b<0 else 3))
    ket=[('L','inner')]*(a>=0)+[('R',j) for j in right]
    bra=[('L',j) for j in left]+[('R','inner')]*(b>=0)
    edges={}
    if a>=0: edges['L','inner']=('L',a)
    if b>=0: edges['R',b]=('R','inner')
    ports_l=[j for j in left if j!=a]
    ports_r=[j for j in right if j!=b]
    for i,j in zip(ports_r,ports_l[::-1] if swap else ports_l):
        edges['R',i]=('L',j)
    return tuple(bra.index(edges[x]) for x in ket)


def signed_count(size,weight,swaps):
    return sum((-1)**j*comb(weight,j)*comb(size-weight,swaps-j)
               for j in range(max(0,swaps+weight-size),min(weight,swaps)+1))


@cache
def profiles(i,j):
    pair=list(zip(PARTS[i],PARTS[j]))
    groups=sorted(set(pair))
    positions=[tuple(p for p,x in enumerate(pair) if x==g) for g in groups]
    n=[len(g) for g in positions]
    records=[]
    for t in product(*(range(x+1) for x in n)):
        perm=[]
        for (a,b),size,num in zip(groups,n,t):
            perm.extend([glue(a,b,0)]*(size-num)+[glue(a,b,1)]*num)
        records.append((t,contract(tuple(sorted(perm)))))
    return positions,n,records


@cache
def coefficients(i,j,weights):
    pos,n,records=profiles(i,j)
    factors=[[signed_count(m,h,t) for t in range(m+1)] for m,h in zip(n,weights)]
    out=Counter()
    for t,(k,e) in records:
        a=prod(col[x] for col,x in zip(factors,t))
        if a: out[k]+=Q(a,3**e)
    return {k:a for k,a in out.items() if a}


def form(i,j,mask):
    pos,n,records=profiles(i,j)
    weights=tuple(sum((mask>>p)&1 for p in g) for g in pos)
    return coefficients(i,j,weights)


def determinant(M):
    den=lcm(*(x.denominator for row in M for x in row))
    A=[[int(x*den) for x in row] for row in M]
    prev=1
    sign=1
    for i in range(len(A)-1):
        j=next((h for h in range(i,len(A)) if A[h][i]),None)
        if j is None: return Q()
        if j!=i:
            A[i],A[j]=A[j],A[i]
            sign=-sign
        for h in range(i+1,len(A)):
            for t in range(i+1,len(A)):
                q,r=divmod(A[i][i]*A[h][t]-A[h][i]*A[i][t],prev)
                assert r==0
                A[h][t]=q
        prev=A[i][i]
    return Q(sign*A[-1][-1],den**len(A))


def previous(path,keys,widths):
    from importlib.util import module_from_spec,spec_from_file_location
    loc=HERE.parent/'three-copy-boundary-swaps'
    spec=spec_from_file_location('earlier_replay',loc/'replay.py')
    replay=module_from_spec(spec)
    spec.loader.exec_module(replay)
    rows,base,old,records=replay.load_six()
    old.extend((k,tuple(w)) for k,w in json.loads((loc/'joint.json').read_text())['new_coordinates'])
    order=old+sorted(set(keys)-set(old))
    vals=replay.ref.load(path,order)
    report=replay.verify_six(rows,base,order,records,vals,widths)
    lam=replay.spectrum(11)
    for sizes in combinations_with_replacement(range(12),3):
        if sum(sizes)!=11: continue
        prof,M=replay.fourier_form(sizes,lam)
        ids=[replay.terminal(sizes,t) for t in prof]
        zs=[vals.get(z,0)/Q(3**e) for z,e in ids]
        b=Q(1,3**min(11,2*(11-max(sizes))))
        assert replay.gap(M,zs,b)>=0
    report['earlier_swap_partitions']=16
    return vals,report


def main():
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('widths')
    p.add_argument('--joint',type=Path)
    p.add_argument('--moments',type=Path,default=HERE/'fit.json')
    args=p.parse_args()
    opts=json.loads(args.moments.read_text())
    values={(k,tuple(w)):Q(x) for (k,w),x in opts['assignment']}
    prev={}
    if args.joint:
        full,prev=previous(args.joint,values.keys(),args.widths)
        values={k:full.get(k,0) for k in values}
    values[()]=Q(1)
    digits=dict(zip([tuple(sites) for sites in zip(*PARTS)],range(11)))
    groups=[[s for s,cell in enumerate(zip(*PARTS)) if cell==c] for c in digits]
    orbits=Counter(sum(sum(1<<p for p in g[:sum((m>>p)&1 for p in g)]) for g in groups)
                   for m in range(2048))
    claimed,factors=json.loads((HERE/'fixed-dual.json').read_text())
    assert len(factors)==len(orbits) and {m for m,R in factors}==set(orbits)
    total=Counter()
    checked=0
    for mask,R in factors:
        d=len(R)
        start=5-d
        assert start==mask.bit_count()%2 and all(len(r)==d for r in R)
        M=[[Q() for i in range(5)] for j in range(5)]
        for i,j in combinations_with_replacement(range(5),2):
            coeff=form(i,j,mask)
            M[i][j]=M[j][i]=sum(a*values[k] for k,a in coeff.items())
            if i<start: continue
            w=sum(x*y for x,y in zip(R[i-start],R[j-start]))
            scale=w*(1 if i==j else 2)*(243**(int(i>0)+int(j>0)))
            if scale:
                for k,a in coeff.items(): total[k]+=scale*a
        for n in range(1,6):
            for inds in combinations(range(5),n):
                assert determinant([[M[i][j] for j in inds] for i in inds])>=0
        checked+=orbits[mask]
    assert checked==2048
    keys=sorted(set(values)-{()})
    data=''.join(' '.join(map(str,(k,len(w),*w)))+'\n' for k,w in keys)
    raw=subprocess.run([args.widths],input=data,text=True,capture_output=True,check=True)
    exp=dict(zip(keys,map(int,raw.stdout.splitlines()),strict=True))
    assert all(values[k]**2*3**exp[k]<=1 for k in keys)
    upper=total[()]
    weight=Q()
    free_upper=total[()]
    for k in keys:
        e=exp[k]
        rad=Q(577350270,10**9) if e%2 else Q(1)
        bound=abs(total[k])*rad/3**(e//2)
        free_upper+=bound
        if k[0]==3:
            upper+=total[k]*Q(1,3**11)
            weight+=abs(total[k])
        else:
            upper+=bound
    assert upper/10**20==Q(claimed)<0
    # For any physical moments the weighted PSD sum is nonnegative.
    # Shifting each third moment by at most delta can increase it by weight*delta.
    deviation=-upper/weight
    print(json.dumps(dict(**prev,frequency_classes=len(orbits),verified_labeled_blocks=checked,
                          principal_minors_per_block=31,verified_radii=len(keys),
                          fixed_third_dual_upper=str(upper/10**20),free_third_dual_upper=str(free_upper/10**20),
                          necessary_maximum_absolute_deviation=str(deviation),
                          deviation_relative_to_uniform=str(deviation*3**11)),indent=2))


if __name__=='__main__':
    main()
