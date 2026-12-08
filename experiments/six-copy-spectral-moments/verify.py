"""Rebuild spectral diagrams and two-site Gram matrices independently of the fit."""
import argparse
from fractions import Fraction as Q
from functools import cache
import gzip
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations,product
import json
from math import lcm,prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np
from sympy import Matrix, Poly, symbols

HERE=Path(__file__).resolve().parent
EXP=HERE.parent
PPT=EXP/'three-copy-positivity-bridge'
SECTOR=EXP/'joint-single-site-sectors'
spec=spec_from_file_location('prior_sector_replay',SECTOR/'replay.py')
sector=module_from_spec(spec)
spec.loader.exec_module(sector)


def powers(r):
    return [tuple(range(r)),tuple((i+1)%r for i in range(r)),tuple((i-1)%r for i in range(r))]


def control():
    state={(0,1,0):1,(1,1,2):-2,(1,2,0):1,(2,1,0):2,(2,0,2):1}
    sites=[]
    for omit in range(3):
        a,b=[i for i in range(3) if i!=omit]
        M=Matrix.zeros(9)
        for x,t in state.items():
            for y,u in state.items():
                if x[omit]==y[omit]:
                    M[x[a]*3+y[b],y[a]*3+x[b]]+=t*u
        norm=sum(t*t for t in state.values())
        assert M.trace()==norm
        for r in range(1,7):
            gates=powers(r)
            order={omit:gates[0],a:gates[1],b:gates[2]}
            trace=0
            for xs in product(state,repeat=r):
                bras=[tuple(xs[order[s][i]][s] for s in range(3)) for i in range(r)]
                trace+=prod(state[x] for x in xs)*prod(state.get(y,0) for y in bras)
            assert (M**r).trace()==trace
        sites.append(omit)
    return 6*len(sites)


def spectral_model():
    cuts=[(a,b,11-a-b) for b in range(1,6) for a in range(1,b+1) if 1<=11-a-b<=5]
    nodes={}
    for a,b,c in cuts:
        data=[((),Q(1))]
        for r in range(1,7):
            ident,cyc,inv=powers(r)
            # The independent reducer splices in reverse vertex order.
            k,e=sector.reduce(tuple(sorted([cyc]*a+[inv]*b+[ident]*c)))
            data.append((k,Q(3)**(b*r-a-b-e)))
        nodes[(a,b,c)]=data
    return nodes


def check_minors(t):
    mats=[[[t[i+j] for i in range(4)] for j in range(4)]]
    for shift,sign in ((2,-1),(1,1),(1,-1)):
        mats.append([[None if None in (t[i+j],t[i+j+shift]) else t[i+j]+sign*t[i+j+shift]
                      for i in range(3)] for j in range(3)])
    bad=[]
    count=0
    for label,arr in zip(('hankel','interval','plus','minus'),mats):
        for size in range(1,len(arr)+1):
            for subset in combinations(range(len(arr)),size):
                block=[[arr[i][j] for j in subset] for i in subset]
                if None in (x for row in block for x in row):
                    continue
                det=Matrix(block).det()
                count+=1
                if det<0:
                    bad.append([label,list(subset),str(det)])
    return count,bad


def all_spectra(nodes,v):
    checked=0
    for cut,data in nodes.items():
        moments=[coeff*v.get(k,0) for k,coeff in data]
        total,bad=check_minors(moments)
        assert total==36 and not bad
        checked+=total
    return checked


@cache
def pair_reduction(key,ab,i,j):
    k,w=key
    array=list(sector.group(k)[0][x] for x in w)
    for pos in (i,j):
        p=list(array[pos])
        a,b=ab
        p[a],p[b]=p[b],p[a]
        array[pos]=tuple(p)
    return sector.reduce(tuple(sorted(array)))


def previous_order():
    _,base,first,_=sector.old.load_six()
    tail=json.loads((sector.THREE/'joint.json').read_text())['new_coordinates']
    order=first+[(k,tuple(w)) for k,w in tail]
    shared={(k,tuple(w)) for (k,w),s in json.loads((PPT/'boundary.json').read_text())['assignment']}
    order+=sorted(shared-set(order))
    orig=sector.old.ref.load(EXP/'six-copy-order-bounds/assignment.json.gz',base)
    cases=list(sector.records(base,orig))
    order+=sorted({k for _,nodes in cases for k,e in nodes if k}-set(order))
    assert len(order)==64990
    return order,cases


def all_pairs(cases):
    pairs=list(combinations(range(11),2))
    groups=[]
    centers=list(dict.fromkeys(diags[0][0] for _,diags in cases))
    idx=0
    for key in centers:
        for ab in combinations(range(key[0]),2):
            chunk=cases[idx:idx+11]
            idx+=11
            g,_,d,_=chunk[0][1]
            assert g[0]==key
            singles=[n[1] for _,n in chunk]
            groups.append(([g]+singles+[pair_reduction(key,ab,i,j) for i,j in pairs],d))
    assert idx==len(cases)
    return groups


def exact_projections(groups,v):
    subsets=[set()]+[{i} for i in range(11)]+[set(p) for p in combinations(range(11),2)]
    kernel=Matrix([[Q(1,3**len(a^b)) for b in subsets] for a in subsets])
    assert all(x>0 for x in kernel.LDLdecomposition(hermitian=False)[1].diagonal())
    inverse=kernel.inv()
    common=lcm(*(Q(x).denominator for x in inverse))
    arr=np.array((common*inverse).tolist(),dtype=object)
    arr=np.vectorize(int,otypes=[object])(arr)
    minimum={}
    for nodes,(k,e) in groups:
        h=[Q(v.get(z,0),3**f) for z,f in nodes]
        den=lcm(*(q.denominator for q in h))
        h=np.array([int(q*den) for q in h],dtype=object)
        gap=Q(v.get(k,0),3**e)-Q(int(h@arr@h),common*den**2)
        assert gap>=0
        degree=nodes[0][0][0]
        minimum[degree]=min(gap,minimum.get(degree,gap))
    return {k:str(x) for k,x in minimum.items()}


def integer_bounds(cut):
    # Rebuild the endpoint via its first two moments and check the polynomial
    # minorants coefficient by coefficient, after subtracting their remainder.
    a,b,c=cut
    D=3**(a+b)
    mean,second=Q(1,3**a),Q(3)**(2*b-11)
    x=symbols('x')
    pairs=[]
    for mu in (mean,-mean):
        u=(second+mu)/(1+mu)
        prob=(second-mu**2)/(1+2*mu+second)
        assert (1-prob)*u-prob==mu and (1-prob)*u*u+prob==second
        count=D*prob
        floor=count.numerator//count.denominator
        dist=min(count-floor,floor+1-count)
        gap=Q(4,15)*(1+u)**3*dist/D
        q=x**2+(2*u-1)*x+3*u**2-2*u+1
        k=2*u*u-u+Q(3,4)
        assert Poly(q-(x+u-Q(1,2))**2-k,x).is_zero and k>0
        hemi=(x+1)*(x-u)**2
        bound=[]
        for degree,quotient,gain in [(3,1,gap),(5,q,k*gap)]:
            polynomial=Poly(x**degree-hemi*quotient,x)
            assert polynomial.degree()<=2
            avg=sum(Q(polynomial.nth(i))*v for i,v in enumerate((1,mu,second)))
            assert avg==(1-prob)*u**degree-prob
            bound.append(avg+gain)
        pairs.append((bound,dist,gap))
    return pairs


def finite_audit(nodes,v):
    failures={}
    gains={}
    for cut,data in nodes.items():
        lo,hi=integer_bounds(cut)
        vals=[data[j][1]*v.get(data[j][0],0) for j in (3,5)]
        failed=[j for i,j in enumerate((3,5)) if not lo[0][i]<=vals[i]<=-hi[0][i]]
        if failed:
            failures[str(cut)]=failed
        gains[str(cut)]=[str(lo[2]),str(hi[2])]
    return failures,gains


def main():
    p=argparse.ArgumentParser()
    p.add_argument('widths')
    p.add_argument('--joint',type=Path)
    args=p.parse_args()
    out=dict(direct_control_traces=control())
    nodes=spectral_model()
    prior,cases=previous_order()
    old=sector.old.ref.load(PPT/'collective-assignment.json.gz',prior)
    audit=json.loads((HERE/'audit.json').read_text())
    known=set(prior)|{()}
    failed=0
    for row in audit['cuts']:
        t=[a*old.get(k,0) if k in known else None for k,a in nodes[tuple(row['cut'])]]
        total,bad=check_minors(t)
        assert [None if x is None else str(x) for x in t]==row['moments']
        assert (total,bad)==(row['known_minors'],row['negative_minors'])
        failed+=bool(bad)
    out['failed_old_cut_types']=failed
    test=json.loads((HERE/'spectra.json').read_text())
    vals={():Q(1),**{(k,tuple(w)):Q(x) for (k,w),x in test['assignment']}}
    for cut,items in test['measures']:
        mass=[(Q(t),Q(w)) for t,w in items]
        assert all(abs(t)<=1 and w>=0 for t,w in mass)
        for r,(k,a) in enumerate(nodes[tuple(cut)]):
            assert sum(w*t**r for t,w in mass)==a*vals[k]
            if r<=4:
                assert k in known and vals[k]==old.get(k,0)
    out['standalone_spectral_minors']=all_spectra(nodes,vals)
    failures,gains=finite_audit(nodes,vals)
    out['standalone_integer_bound_failures']=failures
    out['finite_cubic_gains_lower_upper']=gains
    if args.joint:
        groups=all_pairs(cases)
        added={k for items,d in groups for k,e in items if k}
        added.update(k for data in nodes.values() for k,a in data if k)
        order=prior+sorted(added-set(prior))
        v=sector.old.ref.load(args.joint,order)
        for cut,data in nodes.items():
            assert all(v.get(k,0)==old.get(k,0) for k,a in data[:5])
        out['joint_spectral_minors']=all_spectra(nodes,v)
        assert not finite_audit(nodes,v)[0]
        out['joint_integer_bounds']=4*len(nodes)
        out['minimum_two_site_slack']=exact_projections(groups,v)
        out['two_site_terms']=55*len(groups)
        out['projection_matrices']=len(groups)
        new=order[len(prior):]
        batch=''.join(' '.join(map(str,(k,len(w),*w)))+'\n' for k,w in new)
        proc=subprocess.run([args.widths],input=batch,text=True,capture_output=True,check=True)
        assert all(v.get(k,0)**2*3**e<=1 for k,e in zip(new,map(int,proc.stdout.split()),strict=True))
        out['new_width_bounds']=len(new)
        with TemporaryDirectory() as temp:
            path=Path(temp)/'old-columns.json.gz'
            with gzip.open(path,'wt') as f:
                json.dump([[i,str(v[k])] for i,k in enumerate(prior) if v.get(k,0)],f)
            proc=subprocess.run([sys.executable,'-B',str(PPT/'joint_replay.py'),args.widths,
                                 str(path),'--sectors'],capture_output=True,text=True,check=True)
            out['earlier']=json.loads(proc.stdout)
    print(json.dumps(out,indent=2))


if __name__=='__main__':
    main()
