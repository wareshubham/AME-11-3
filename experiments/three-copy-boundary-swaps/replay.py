"""Verify the swap-orbit bounds in the full 2^11 labeled Walsh basis."""
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations, combinations_with_replacement, islice
import json
from math import comb
from pathlib import Path
import subprocess
import sys
import numpy as np

HERE=Path(__file__).resolve().parent
SPLIT=HERE.parent/'six-copy-split-cones'
spec=spec_from_file_location('previous_splits',SPLIT/'verify.py')
prior=module_from_spec(spec)
spec.loader.exec_module(prior)
ref=prior.reflection


def hadamard(x):
    a=x.copy()
    width=1
    while width<len(a):
        for i in range(0,len(a),2*width):
            l,r=a[i:i+width].copy(),a[i+width:i+2*width].copy()
            a[i:i+width],a[i+width:i+2*width]=l+r,l-r
        width*=2
    return a


def spectrum(n):
    raw=np.array([3**(n//2-min(m.bit_count(),n-m.bit_count())) for m in range(1<<n)])
    return [Q(int(x),3**(n//2)) for x in hadamard(raw)]


def fourier_form(sizes,lam):
    n=sum(sizes)
    counts=[]
    for mask in range(1<<n):
        pos=0
        current=[]
        for m in sizes:
            current.append(((mask>>pos)&((1<<m)-1)).bit_count())
            pos+=m
        complement=tuple(m-j for m,j in zip(sizes,current))
        counts.append(min(tuple(current),complement))
    prof=sorted(set(counts))
    incidence=np.zeros((1<<n,len(prof)),dtype=np.int64)
    for mask,t in enumerate(counts):
        incidence[mask,prof.index(t)]=1
    modes=hadamard(incidence)
    M=np.full((len(prof),len(prof)),Q(0))
    for val in set(lam):
        block=modes[[i for i,x in enumerate(lam) if x==val],:]
        if not val:
            assert not np.any(block)
            continue
        M+=(block.T@block).astype(object)*Q(1,(1<<n)*val)
    return prof,M


def terminal(sizes,counts):
    wires=[]
    for b,(m,s) in enumerate(zip(sizes,counts)):
        a,c=sorted({0,1,2}-{b})
        wires.extend([(a,c,b)]*(m-s)+[(c,a,b)]*s)
    return ref.contract(wires,3)


def negative_modes(sizes,prof,values,lam,b):
    """Small set of orthogonal Fourier sectors already exceeding the norm."""
    def counts(mask):
        start=0
        out=[]
        for size in sizes:
            out.append(((mask>>start)&((1<<size)-1)).bit_count())
            start+=size
        return tuple(out)
    types=[counts(mask) for mask in range(len(lam))]
    labeled=[]
    for t in types:
        u=min(t,tuple(m-v for m,v in zip(sizes,t)))
        labeled.append(values[prof.index(u)])
    transform=hadamard(np.array(labeled,dtype=object))
    contributions=Counter()
    for t,z,l in zip(types,transform,lam):
        if l:
            contributions[t]+=z*z/(len(lam)*l)
        else:
            assert z==0
    chosen=[]
    total=Q()
    for t,value in contributions.most_common():
        chosen.append(dict(frequency_counts=t,projection_norm_squared=str(value)))
        total+=value
        if total>b:
            return dict(sectors=chosen,norm_budget=str(b),excess=str(total-b))
    raise AssertionError("negative block has no excess Fourier energy")


def gap(M,vec,b):
    # Minimize the Fourier norm over all undetermined orbit overlaps.
    y=np.array([x if x is not None else Q() for x in vec],dtype=object)
    unknown=[i for i,x in enumerate(vec) if x is None]
    if unknown:
        A=M[np.ix_(unknown,unknown)].copy()
        rhs=-(M@y)[unknown]
        for i in range(len(unknown)):
            assert A[i,i]>0
            for j in range(i+1,len(unknown)):
                f=A[j,i]/A[i,i]
                A[j,i:] -= f*A[i,i:]
                rhs[j] -= f*rhs[i]
        for i in reversed(range(len(unknown))):
            y[unknown[i]]=(rhs[i]-sum(A[i,j]*y[unknown[j]]
                                      for j in range(i+1,len(unknown))))/A[i,i]
    return b-y@(M@y)


def load_six():
    rows=[r for bg,b in islice(prior.backgrounds(113006),30000) if (r:=prior.relation(bg,b))]
    base=sorted(set().union(*rows)-{()})
    old=ref.load(SPLIT.parent/'six-copy-order-bounds/assignment.json.gz',base)
    records=[]
    for k in range(3,7):
        for z in islice((z for z in base if z[0]==k and old.get(z,0)),20):
            vertices=set(range(2*k))
            for s in range(max(1,2*k-6),min(6,2*k-1)+1):
                for js in combinations(range(1,2*k),s-1):
                    part={0,*js}
                    records.append((z,prior.double(z,part),prior.double(z,vertices-part)))
    keys=base+sorted({t for z,l,r in records for t,e in (l,r)}-set(base)-{()})
    assert len(keys)==64568 and len(records)==18960
    return rows,base,keys,records


def verify_six(rows,base,keys,records,v,width_exe):
    assert all(sum(a*v.get(k,0) for k,a in row.items())==0 for row in rows)
    signs=closures=0
    for k in base:
        cut=ref.find_cut(k)
        if cut:
            signs+=1
            assert v.get(k,0)>=0
            for z,e,L in ref.closure_terms(k,cut):
                closures+=1
                assert v.get(z,0)**2<=v.get(k,0)*3**(L+2*e)
    for z,(a,e),(b,f) in records:
        aa,bb=v.get(a,0),v.get(b,0)
        assert min(aa,bb)>=0 and aa*bb>=3**(e+f)*v.get(z,0)**2
    assert (signs,closures)==(284,445)
    data=''.join(' '.join(map(str,(k,len(w),*w)))+'\n' for k,w in keys)
    output=subprocess.run([width_exe],input=data,text=True,capture_output=True,check=True)
    exponents=list(map(int,output.stdout.splitlines()))
    assert len(exponents)==len(keys) and all(v.get(k,0)**2*3**e<=1 for k,e in zip(keys,exponents))
    return dict(original_rows=30000,nonempty_rows=len(rows),width_bounds=len(keys),
                signs=signs,closures=closures,split_grams=len(records))


def main():
    audit=json.loads((HERE/'result.json').read_text())
    joint=json.loads((HERE/'joint.json').read_text())
    rows,base,keys,records=load_six()
    incumbent=ref.load(SPLIT/'assignment.json.gz',keys)
    known=set(keys)|{()}
    lam=spectrum(11)
    assert [str(lam[(1<<k)-1]) for k in range(12)]==audit['walsh_eigenvalues']
    small={():Q(1)}
    for (k,w),v in joint.get('boundary_only',[]):
        small[k,tuple(w)]=Q(v)
    tail=[(k,tuple(w)) for k,w in joint['new_coordinates']]
    full=ref.load(HERE/'assignment.json.gz',keys+tail) if joint.get('exact_joint') else None
    outcome=[]
    for sizes,r in zip((t for t in combinations_with_replacement(range(12),3) if sum(t)==11),
                       audit['partitions'],strict=True):
        assert list(sizes)==r['sizes']
        prof,M=fourier_form(sizes,lam)
        ids=[terminal(sizes,t) for t in prof]
        b=Q(1,3**min(11,2*(11-max(sizes))))
        def check(v,domain):
            zs=[v.get(k,0)/Q(3**e) if k in domain else None for k,e in ids]
            return gap(M,zs,b)
        assert check({():Q(1)},{()})==Q(r['forced_gap'])
        assert check(incumbent,known)==Q(r['assignment_gap'])
        out=dict(sizes=sizes,original_gap=r['assignment_gap'])
        if all(z in known for z,e in ids) and Q(r['assignment_gap'])<0:
            xs=[incumbent.get(z,0)/Q(3**e) for z,e in ids]
            out['excess_sectors']=negative_modes(sizes,prof,xs,lam,b)
        if len(small)>1:
            assert all(z in small for z,e in ids)
            delta=check(small,small.keys())
            assert delta>=0
            out['boundary_only_gap']=str(delta)
        if full:
            assert all(z in known or z in tail for z,e in ids)
            delta=check(full,known|set(tail))
            assert delta>=0
            out['joint_gap']=str(delta)
        outcome.append(out)
    result=dict(walsh_masks=2048,partitions=outcome)
    if full:
        result['six_copy']=verify_six(rows,base,keys+tail,records,full,sys.argv[1])
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
