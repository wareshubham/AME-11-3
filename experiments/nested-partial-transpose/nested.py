"""Nested partial-transpose moment matrices on all one-site extensions."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
SOURCE = EXP/'six-copy-spectral-moments'
sys.path.insert(0,str(SOURCE))
from spectral import cut_types, group, reduce_word

spec = spec_from_file_location('six_spectral_replay',SOURCE/'verify.py')
old = module_from_spec(spec)
spec.loader.exec_module(old)


def scales(cut,side):
    a,b,c = cut
    left,right = a+(side==0),b+(side==1)
    return max(min(left,11-left),min(right,11-right))


@cache
def node(cut,side,p,q):
    if not p+q:
        return (),Q(1)
    a,b,c=cut
    n=p+q
    ident=tuple(range(n))
    cycle=ident[1:]+ident[:1]
    inv=ident[-1:]+ident[:-1]
    tail=ident[p:]
    end=ident[:p]+(tail[1:]+tail[:1] if side==0 else tail[-1:]+tail[:-1])
    index=group(n)[1]
    seq=[index[cycle]]*a+[index[inv]]*b+[index[end]]+[index[ident]]*(c-1)
    k,e=reduce_word(n,tuple(sorted(seq)))
    return k,Q(3)**(b*p+scales(cut,side)*q-a-b-int(q>0)-e)


def polys(degree):
    return [(i,s-i) for s in range(degree+1) for i in range(s+1)]


def linear(cut,side,terms):
    out=Counter()
    for (i,j),coef in terms:
        k,f=node(cut,side,i,j)
        out[k]+=coef*f
    return {k:v for k,v in out.items() if v}


def model():
    blocks=[]
    def record(cut,side,name,basis,terms):
        data=[]
        for l in range(len(basis)):
            for r in range(l+1):
                i,j=(x+y for x,y in zip(basis[l],basis[r]))
                data.append(linear(cut,side,terms(i,j)))
        blocks.append(((cut,side,name),len(basis),data))
    for cut in cut_types():
        for side in (0,1):
            h=Q(3)**(scales(cut,side)-cut[1]-1)
            ratio=Q(3)**(scales(cut,side)-scales(cut,1-side))
            for i in range(6):
                k,v=node(cut,side,i,1)
                z,u=node(cut,side,i+1,0)
                assert (k,v)==(z,h*u)
            for i in range(5):
                k,v=node(cut,side,i,2)
                z,u=node(cut,1-side,i,2)
                assert (k,v)==(z,ratio**2*u)
            def local(name,weight,degree):
                record(cut,side,name,polys(degree),
                       lambda i,j:[((i+p,j+q),a) for (p,q),a in weight.items()])
            local('plain',{(0,0):1},3)
            for x,y in ((1,0),(0,1)):
                for sign in (-1,1):
                    local(f'linear-{x}{y}-{sign}',{(0,0):1,(x,y):sign},2)
                local(f'interval-{x}{y}',{(0,0):1,(2*x,2*y):-1},2)
            for s,t in product((-1,1),repeat=2):
                local(f'corner-{s}-{t}',{(0,0):1,(1,0):s,(0,1):t,(1,1):s*t},2)
            local('both-intervals',{(0,0):1,(2,0):-1,(0,2):-1,(2,2):1},1)
            basis=[(i,0) for i in range(3)]
            record(cut,side,'conditional-variance',basis,
                   lambda i,j:[((i,2),1),((i+2,0),-h*h)])
            record(cut,side,'sibling-second-cap',basis,
                   lambda i,j:[((i,0),min(1,ratio**2)),((i,2),-1)])
            # Integrated call-price difference for Y and E[Y|X]=hX.
            def peano(i,j,offset):
                m=i+2+offset
                return [((0,m),Q(1,m*(m-1))),((m,0),-h**m/(m*(m-1)))]
            record(cut,side,'convex-order',basis,lambda i,j:peano(i,j,0))
            record(cut,side,'convex-order-interval',basis[:2],
                   lambda i,j:peano(i,j,0)+[(pq,-f) for pq,f in peano(i,j,2)])
    return blocks


def prior_values(keys):
    order,cases=old.previous_order()
    groups=old.all_pairs(cases)
    spectral=old.spectral_model()
    added={k for items,d in groups for k,e in items if k}
    added.update(k for data in spectral.values() for k,a in data if k)
    order+=sorted(added-set(order))
    assert len(order)==65064
    v=old.sector.old.ref.load(SOURCE/'assignment.json.gz',order)
    covered=set(order)|{()}
    return {k:v.get(k,Q()) for k in keys if k in covered}


def triangle(data,values):
    return [sum(c*values[k] for k,c in row.items()) if row.keys()<=values.keys() else None
            for row in data]


def at(entries,i,j):
    i,j=sorted((i,j))
    return entries[j*(j+1)//2+i]


def psd(A):
    A=[row.copy() for row in A]
    for k in range(len(A)):
        v=A[k][k]
        if v<0 or (not v and any(A[k][k+1:])):
            return False
        if v:
            for i in range(k+1,len(A)):
                z=Q(A[k][i],v)
                for j in range(i,len(A)):
                    A[i][j]-=z*A[k][j]
    return True


def assess(blocks,values):
    failures=[]
    complete=0
    for label,size,data in blocks:
        entries=triangle(data,values)
        missing=any(x is None for x in entries)
        complete+=not missing
        # Only maximal fully specified principal submatrices need a PSD check.
        subsets=[]
        for ix in ([tuple(range(size))] if not missing else
                   (ix for s in range(size,0,-1) for ix in combinations(range(size),s))):
            if any(set(ix)<=other for other in subsets):
                continue
            M=[[at(entries,i,j) for j in ix] for i in ix]
            if any(x is None for row in M for x in row):
                continue
            subsets.append(set(ix))
            if not psd(M):
                # Shrink this exact witness to an inclusion-minimal principal failure.
                inds=list(ix)
                for k in ix:
                    test=[i for i in inds if i!=k]
                    if not psd([[at(entries,i,j) for j in test] for i in test]):
                        inds=test
                failures.append([label,inds])
                break
    return dict(blocks=len(blocks),fully_specified=complete,failures=failures)


def main():
    blocks=model()
    keys=sorted({k for _,_,rows in blocks for row in rows for k in row})
    v=prior_values(keys)
    audit=assess(blocks,v)
    audit.update(terminals=len(keys)-1,known_terminals=len(v)-1,
                 prior=[[k,str(v[k])] for k in sorted(v) if k])
    (HERE/'audit.json').write_text(json.dumps(audit,indent=2)+'\n')
    print(audit['blocks'],audit['fully_specified'],len(keys)-1,len(v)-1,len(audit['failures']))


if __name__=='__main__':
    main()
