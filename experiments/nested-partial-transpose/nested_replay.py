"""Independent network, characteristic-polynomial and tensor checks."""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations, product
import gzip
import json
from math import comb,lcm,prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import numpy as np
from sympy import Matrix

HERE=Path(__file__).resolve().parent
SRC=HERE.parent/'six-copy-spectral-moments'
spec=spec_from_file_location('previous_spectral_replay',SRC/'verify.py')
prev=module_from_spec(spec)
spec.loader.exec_module(prev)
TYPES=sorted((a,b,11-a-b) for a in range(1,6) for b in range(a,6) if 1<=11-a-b<=5)


def extend(cut,s):
    a,b,c=cut
    return (*sorted((a+(s==0),b+(s==1))),c-1)


def power_scale(cut,s):
    a,b,_=extend(cut,s)
    return max(min(a,11-a),min(b,11-b))


def perm(r,active,sign):
    a=list(range(r))
    for j,i in enumerate(active):
        a[i]=active[(j+sign)%len(active)]
    return tuple(a)


@cache
def diagram(cut,s,p,q):
    a,b,c=cut
    r=p+q
    if not r: return (),Q(1)
    # Place the parent copies first, and reverse every cycle.
    allsites=tuple(range(r))
    small=tuple(range(q))
    gates=[perm(r,allsites,-1)]*a+[perm(r,allsites,1)]*b
    gates+=[perm(r,small,1 if s else -1)]+[tuple(range(r))]*(c-1)
    z,e=prev.sector.reduce(tuple(sorted(gates)))
    return z,Q(3)**(p*b+q*power_scale(cut,s)-a-b-bool(q)-e)


def basis(n):
    return [(i,d-i) for d in range(n+1) for i in range(d+1)]


def tests(cut,s,table):
    def linear(terms):
        if any(table.get((p,q)) is None for p,q,w in terms if w):
            return None
        return sum(w*table[p,q] for p,q,w in terms if w)
    def make(b,f):
        return [[linear(f(i+m,j+n)) for m,n in b] for i,j in b]
    weights={'plain':(3,[(0,0,1)])}
    for i,j in ((1,0),(0,1)):
        for t in (-1,1):
            weights[f'linear-{i}{j}-{t}']=(2,[(0,0,1),(i,j,t)])
        weights[f'interval-{i}{j}']=(2,[(0,0,1),(2*i,2*j,-1)])
    for a,b in product((-1,1),repeat=2):
        weights[f'corner-{a}-{b}']=(2,[(0,0,1),(1,0,a),(0,1,b),(1,1,a*b)])
    weights['both-intervals']=(1,[(0,0,1),(2,0,-1),(0,2,-1),(2,2,1)])
    for name,(n,W) in weights.items():
        yield name,make(basis(n),lambda i,j:[(i+p,j+q,w) for p,q,w in W])
    h=Q(3)**(power_scale(cut,s)-cut[1]-1)
    k=min(1,Q(3)**(2*(power_scale(cut,s)-power_scale(cut,1-s))))
    one=[(0,0),(1,0),(2,0)]
    yield 'conditional-variance',make(one,lambda i,j:[(i,2,1),(i+2,0,-h*h)])
    yield 'sibling-second-cap',make(one,lambda i,j:[(i,0,k),(i,2,-1)])
    def integ(n):
        d=Q(1,n*(n-1))
        return [(0,n,d),(n,0,-d*h**n)]
    yield 'convex-order',make(one,lambda i,j:integ(i+2))
    yield 'convex-order-interval',make(one[:2],lambda i,j:integ(i+2)+[(p,q,-w) for p,q,w in integ(i+4)])


def psd(A):
    den=lcm(*(Q(t).denominator for row in A for t in row))
    M=Matrix([[int(t*den) for t in row] for row in A])
    return all(c>=0 for c in (-M).charpoly().all_coeffs())


def trace_control():
    psi={(0,1,0,0):1,(1,0,2,0):-1,(0,0,1,0):2,(2,0,0,0):1,(1,2,1,1):1}
    D=np.zeros((3,3,3,3),dtype=np.int64)
    for k,a in psi.items(): D[k]=a
    T=D.reshape(27,3)
    R=(T@T.T).reshape((3,)*6)
    child=np.trace(R,axis1=2,axis2=5).transpose(0,3,2,1).reshape(9,9)
    X=np.kron(child,np.eye(3,dtype=np.int64))
    parents=[R.transpose(0,4,2,3,1,5).reshape(27,27),R.transpose(0,4,5,3,1,2).reshape(27,27)]
    states=list(psi)
    count=0
    for r in range(1,7):
        copies=np.array(list(product(range(len(states)),repeat=r)),dtype=int)
        tuples=np.array(states)[copies]
        amps=np.prod(np.array(list(psi.values()))[copies],axis=1)
        for p in range(r+1):
            q=r-p
            for s,Y in enumerate(parents):
                gates=[perm(r,list(range(r)),1),perm(r,list(range(r)),-1),
                       perm(r,list(range(p,r)),1 if s==0 else -1),tuple(range(r))]
                bra=[tuples[:,g,j] for j,g in enumerate(gates)]
                raw=int(amps@np.prod(D[tuple(bra)],axis=1))
                tr=int(np.trace(np.linalg.matrix_power(X,p)@np.linalg.matrix_power(Y,q)))
                assert raw*(3 if q==0 else 1)==tr
                count+=1
    return count


def five_qubit_control():
    # Unnormalized cycle graph amplitudes; the squared norm is 32.
    T=np.array([(-1)**sum(v[i]*v[(i+1)%5] for i in range(5))
                for v in product(range(2),repeat=5)],dtype=np.int64).reshape((2,)*5)
    for pair in combinations(range(5),2):
        rest=sorted(set(range(5))-set(pair))
        P=T.transpose((*pair,*rest)).reshape(4,8)
        assert np.array_equal(P@P.T,8*np.eye(4))
    total=0
    for omit in range(5):
        keep=sorted(set(range(5))-{omit})
        for A in combinations(keep,2):
            if keep[0] not in A: continue
            B=sorted(set(keep)-set(A))
            R=T.transpose((*A,*B,omit)).reshape(16,2)
            # X = Xint/8, since scaling by 4 removes two normalization factors of 2.
            X=(R@R.T).reshape(4,4,4,4).transpose(0,3,2,1).reshape(16,16)
            square=(X@X).reshape((2,)*8)
            for i in range(4):
                tr=np.trace(square,axis1=i,axis2=i+4).reshape(8,8)
                assert np.array_equal(tr,64*np.eye(8))
                total+=1
    return total


def load_order():
    order,cases=prev.previous_order()
    groups=prev.all_pairs(cases)
    more={k for items,d in groups for k,e in items if k}
    more.update(k for seq in prev.spectral_model().values() for k,a in seq if k)
    order+=sorted(more-set(order))
    assert len(order)==65064
    return order


def contraction_test(oldv,newv,known):
    archived=json.loads((HERE/'audit.json').read_text())
    failed={(tuple(c),s,name):ix for (c,s,name),ix in archived['failures']}
    expected={}; samples=[]; checked=0
    for c in TYPES:
        for s in (0,1):
            h=Q(3)**(power_scale(c,s)-c[1]-1)
            for i in range(6):
                z,w=diagram(c,s,i,1); k,t=diagram(c,s,i+1,0)
                assert z==k and w==h*t
            for i in range(5):
                z,w=diagram(c,s,i,2); k,t=diagram(c,1-s,i,2)
                assert z==k and w==t*Q(3)**(2*(power_scale(c,s)-power_scale(c,1-s)))
                if c[1]==5:
                    k,t=diagram(c,s,i,0)
                    assert z==k and w==t/3
            def tab(v,allowed):
                return {(i,j):(w*v.get(k,0) if k in allowed else None)
                        for i,j in basis(6) for k,w in [diagram(c,s,i,j)]}
            new_terms=tab(newv,newv.keys())
            assert None not in new_terms.values()
            for name,M in tests(c,s,new_terms):
                assert psd(M),(c,s,name)
                checked+=1
            for name,M in tests(c,s,tab(oldv,known)):
                key=c,s,name
                if key not in failed: continue
                ix=failed[key]
                det=Matrix([[M[i][j] for j in ix] for i in ix]).det()
                assert det<0
                expected[key]=True
                samples.append((len(ix),len(str(det)),c,s,name,ix,str(det)))
    assert expected.keys()==failed.keys()
    sample=min(samples)
    return dict(positive_blocks=checked,verified_incumbent_failures=len(expected),
                small_negative_minor=dict(child=sample[2],arm=sample[3],block=sample[4],
                                          indices=sample[5],determinant=sample[6]))


def erasure_slacks(values):
    slacks={}
    for a in range(1,6):
        n=a+5
        degree=10 if a==5 else a
        K=sum((-1)**j*comb(degree,j)*Q(3)**(10-n-j-min(n-j,11-n+j)) for j in range(degree+1))
        c=(a,5,6-a)
        def tr(p):
            k,f=diagram(c,0,p,0)
            return f*values[k]
        slacks[a]=K*(tr(4)-Q(1,9))-(tr(3)-Q(1,3**(a+1)))**2
    return slacks


def preserved_inputs(values):
    old = {(k,tuple(word)):Q(v) for (k,word),v in json.loads((HERE/'audit.json').read_text())['prior']}
    boundary = SRC.parent/'three-copy-positivity-bridge/boundary.json'
    fourier = {(k,tuple(word)) for (k,word),v in json.loads(boundary.read_text())['assignment']}
    scalar = {diagram(cut, 0, r, 0)[0] for cut in TYPES for r in (3,4)}
    wanted = (fourier | scalar) & old.keys()
    assert len(wanted) == 27
    return sum(values[k] == old[k] for k in wanted)


def fractional_audit(values):
    module = spec_from_file_location('fractional_mass', SRC.parent/'six-copy-fractional-mass/replay.py')
    bound = module_from_spec(module)
    module.loader.exec_module(bound)
    failures = []
    for cut in TYPES:
        moments = []
        for degree in range(7):
            key, scale = diagram(cut, 0, degree, 0)
            moments.append(scale * values[key])
        for sign in (-1, 1):
            endpoint = bound.endpoint(*cut[:2], moments, sign)
            failures.extend((cut, sign, row['degree']) for row in endpoint['checks'] if not row['passes'])
    return dict(checked=4*len(TYPES), failures=failures)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('widths')
    p.add_argument('--certificate',type=Path,default=HERE/'assignment.json.gz')
    p.add_argument('--moments',type=Path,default=HERE/'fit.json')
    args=p.parse_args()
    result=dict(control_mixed_traces=trace_control(),control_one_site_traces=five_qubit_control())
    order=load_order()
    src=(gzip.decompress(args.moments.read_bytes()) if args.moments.suffix=='.gz' else args.moments.read_bytes())
    fit={(k,tuple(w)):Q(v) for (k,w),v in json.loads(src)['assignment']}
    allkeys={k for c in TYPES for s in (0,1) for p,q in basis(6) for k,w in [diagram(c,s,p,q)] if k}
    assert allkeys==fit.keys()
    prior=prev.sector.old.ref.load(SRC/'assignment.json.gz',order)
    fullorder=order+sorted(allkeys-set(order))
    v=prev.sector.old.ref.load(args.certificate,fullorder)
    active={k:v.get(k,0) for k in allkeys|{()}}
    assert active=={():Q(1),**fit}
    result.update(contraction_test(prior,active,set(order)|{()}))
    assert all(q>=0 for q in erasure_slacks(active).values())
    result['full_support_bounds']=5
    result['fractional_mass']=fractional_audit(active)
    assert not result['fractional_mass']['failures']
    result['preserved_fourier_and_low_degree']=preserved_inputs(active)
    assert result['preserved_fourier_and_low_degree']==27
    result['coordinates']=len(fullorder)
    new=fullorder[len(order):]
    raw=''.join(' '.join(map(str,(k,len(w),*w)))+'\n' for k,w in new)
    proc=subprocess.run([args.widths],input=raw,text=True,capture_output=True,check=True)
    assert all(v.get(k,0)**2*3**e<=1 for k,e in zip(new,map(int,proc.stdout.split()),strict=True))
    with TemporaryDirectory() as temp:
        path=Path(temp)/'prefix.json.gz'
        with gzip.open(path,'wt') as f:
            json.dump([[i,str(v[k])] for i,k in enumerate(order) if v.get(k,0)],f)
        sub=subprocess.run([sys.executable,'-B',str(SRC/'verify.py'),args.widths,'--joint',str(path)],
                           text=True,capture_output=True,check=True)
        result['previous']=json.loads(sub.stdout)
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
