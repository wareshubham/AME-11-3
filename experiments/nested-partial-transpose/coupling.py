"""Fit actual discrete spectral couplings shared at every neighboring cut."""
import argparse
from fractions import Fraction as Q
from functools import reduce
import gzip
from itertools import product
import json
from math import gcd, isqrt, lcm

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from nested import HERE, SOURCE, cut_types, node, scales
from measures import widths
from multiplicity import endpoints


def rational_solution(rows,bounds,x):
    """Eliminate on the LP support with primitive integer operations."""
    assigned={}
    for i,(lo,hi) in enumerate(bounds):
        if lo is not None and abs(x[i]-float(lo))<1e-11:
            assigned[i]=lo
        elif hi is not None and abs(x[i]-float(hi))<1e-11:
            assigned[i]=hi
    def primitive(eq):
        g=reduce(gcd,(abs(a) for a in eq.values()),0) or 1
        return {i:a//g for i,a in eq.items() if a}
    active=[]
    for terms,b in rows:
        b-=sum(a*assigned[i] for i,a in terms.items() if i in assigned)
        eq={i:a for i,a in terms.items() if i not in assigned and a}
        if b: eq[-1]=-b
        if eq:
            den=lcm(*(v.denominator for v in eq.values()))
            active.append(primitive({i:int(v*den) for i,v in eq.items()}))
    history=[]
    while active:
        active.sort(key=len,reverse=True)
        eq=active.pop()
        candidates=set(eq)-{-1}
        if not candidates:
            return None
        pivot=min(candidates,key=lambda i:(abs(eq[i]).bit_length(),i))
        history.append((pivot,eq))
        a=eq[pivot]
        next_rows=[]
        for row in active:
            b=row.get(pivot,0)
            if b:
                g=gcd(a,b)
                aa,bb=a//g,b//g
                row=primitive({i:aa*row.get(i,0)-bb*eq.get(i,0) for i in row.keys()|eq.keys()})
            if row: next_rows.append(row)
        active=next_rows
    free=set(range(len(x)))-assigned.keys()-{p for p,e in history}
    assigned.update({i:Q(float(x[i])).limit_denominator(10**12) for i in free})
    for p,eq in reversed(history):
        assigned[p]=-Q(eq.get(-1,0)+sum(a*assigned[i] for i,a in eq.items() if i not in (p,-1)),eq[p])
    if any((lo is not None and assigned[i]<lo) or (hi is not None and assigned[i]>hi)
           for i,(lo,hi) in enumerate(bounds)):
        return None
    assert all(sum(a*assigned[i] for i,a in terms.items())==b for terms,b in rows)
    return assigned


def parent_type(cut,side):
    a,b,c=cut
    return (*sorted((a+(side==0),b+(side==1))),c-1)


def make_problem(den,exe,full=True,flat=False):
    cuts=cut_types()
    edges=[(c,s) for c in cuts for s in (0,1)]
    types=sorted(set(cuts)|{parent_type(c,s) for c,s in edges})
    grid={c:([Q(-1),Q(0),Q(1)] if c[1]==6 else [Q(i,den) for i in range(-den,den+1)]) for c in types}
    keys=sorted({k for cut,s in edges for p in range(7) for q in range(7-p) if full or p*q==0
                 for k,f in [node(cut,s,p,q)] if k})
    exp=widths(exe,keys)
    step={k:Q(1,3**(exp[k]//2)) for k in keys}
    rows=[]
    counter=0
    marg={}
    bounds=[]
    def variable(lo=Q(),hi=None):
        nonlocal counter
        i=counter
        counter+=1
        bounds.append((lo,hi))
        return i
    def row(terms,b=0):
        eq={i:v for i,v in terms.items() if v}
        if eq or b: rows.append((eq,Q(b)))
    for c in types:
        for x in grid[c]: marg[c,x]=variable()
        row({marg[c,x]:1 for x in grid[c]},1)
        if c[1]==6:
            # Six-site side carries the maximally entangled partner and the
            # purification of the omitted subsystem. Rank fraction is 1/3.
            mean=Q(3)**(5-c[0]-c[1])
            for x,weight in zip(grid[c],((Q(1,3)-mean)/2,Q(2,3),(Q(1,3)+mean)/2)):
                bounds[marg[c,x]]=(weight,weight)
    z={}
    for k in keys:
        radius=Q(isqrt(2**80//3),2**40) if exp[k]%2 else Q(1)
        z[k]=variable(-radius,radius)
    def link(terms,key,coef):
        if key:
            terms[z[key]]=-coef*step[key]
            row(terms)
        else:
            row(terms,coef)
    for c in cuts:
        for p in range(1,7):
            link({marg[c,x]:x**p for x in grid[c]},*node(c,0,p,0))
    cells={}
    for c,s in edges:
        d=parent_type(c,s)
        h=Q(3)**(scales(c,s)-c[1]-1)
        for x,y in product(grid[c],grid[d]):
            cells[c,s,x,y]=variable()
        for x in grid[c]:
            terms={cells[c,s,x,y]:1 for y in grid[d]}
            terms[marg[c,x]]=-1
            row(terms)
            row({cells[c,s,x,y]:y-h*x for y in grid[d]})
        for y in grid[d]:
            terms={cells[c,s,x,y]:1 for x in grid[c]}
            terms[marg[d,y]]=-1
            row(terms)
        if full:
            for p in range(1,5):
                for q in range(2,7-p):
                    # q=2 is identical across siblings after rescaling.
                    if q==2 and s==1: continue
                    link({cells[c,s,x,y]:x**p*y**q for x,y in product(grid[c],grid[d])},*node(c,s,p,q))
    for c in cuts:
        d0,d1=parent_type(c,0),parent_type(c,1)
        f=Q(3)**(2*(scales(c,0)-scales(c,1)))
        for x in grid[c]:
            terms={cells[c,0,x,y]:y*y for y in grid[d0]}
            terms.update({cells[c,1,x,y]:-f*y*y for y in grid[d1]})
            row(terms)
            if flat and c[1]==5:
                row({cells[c,0,x,y]:y*y-Q(1,3) for y in grid[d0]})
    # For p=0 the parent spectra are already prescribed by their common
    # marginal, including the known eigenvalues of each six-site side.
    for c,s in edges:
        d=parent_type(c,s)
        if d[1]==6:
            for q in range(1,7):
                link({marg[d,y]:y**q for y in grid[d]},*node(c,s,0,q))
    for c in cuts:
        lower,reflected=endpoints(c)
        for p,tag in [(3,'cubic'),(5,'fifth')]:
            k,f=node(c,0,p,0)
            lo,hi=bounds[z[k]]
            bounds[z[k]]=(max(lo,lower[tag]/(f*step[k])),min(hi,-reflected[tag]/(f*step[k])))
    I,J,V,bs=[],[],[],[]
    for i,(eq,b) in enumerate(rows):
        m=max(abs(a) for a in eq.values())
        for j,a in eq.items():
            I.append(i); J.append(j); V.append(float(a/m))
        bs.append(float(b/m))
    matrix=coo_matrix((V,(I,J)),shape=(len(bs),counter)).tocsr()
    return rows,bounds,step,z,marg,cells,matrix,bs


def main():
    p=argparse.ArgumentParser()
    p.add_argument('widths')
    p.add_argument('--den',type=int,choices=[12,24],default=12)
    p.add_argument('--scalar',action='store_true',help='use only scalar moment pins and shared marginals')
    p.add_argument('--flat',action='store_true',help='require the flat conditional square at each atom')
    p.add_argument('--fourth-only',action='store_true',help='test the shared fourth-order pins alone')
    p.add_argument('--shared-prefix',action='store_true',
                   help='hold the 70 terminals shared with the full verified assignment fixed')
    args=p.parse_args()
    if args.shared_prefix and (not args.flat or args.scalar or args.fourth_only):
        p.error('the shared-prefix trial requires full mixed moments and --flat')
    outpath=HERE/('scalar' if args.scalar else 'coupling')
    outpath=outpath.with_name(outpath.name+('-flat' if args.flat else '')+f'-{args.den}.json')
    if args.shared_prefix:
        outpath=outpath.with_name(outpath.stem+'-prefix.json')
    rows,bounds,step,z,marg,cells,A,b=make_problem(args.den,args.widths,not args.scalar,args.flat)
    fit={(k,tuple(w)):Q(v) for (k,w),v in json.loads((HERE/'fit.json').read_text())['assignment']}
    prior={(k,tuple(w)):Q(v) for (k,w),v in json.loads((HERE/'audit.json').read_text())['prior']}
    four={(k,tuple(w)) for (k,w),v in json.loads((SOURCE.parent/'three-copy-positivity-bridge/boundary.json').read_text())['assignment']}
    spec={node(c,0,i,0)[0] for c in cut_types() for i in range(3,7)}
    out=dict(rows=A.shape[0],columns=A.shape[1],grid_denominator=args.den,attempts=[])
    trials=[('nested',fit),('input_fourth',{k:v for k,v in prior.items() if k in four or k in spec and k[0]<=4}),
                         ('input_third',{k:v for k,v in prior.items() if k[0]==3}),('free',{})]
    if args.shared_prefix:
        trials=[('shared_prefix',{k:fit[k] for k in prior})]
    for name,desired in trials:
        if args.fourth_only and name!='input_fourth': continue
        if args.flat and name=='nested': continue
        box=bounds.copy()
        for k,v in desired.items():
            if k in z: box[z[k]]=(v/step[k],v/step[k])
        result=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=b,bounds=box,method='highs-ipm' if args.flat else 'highs-ds',
                       options={'time_limit':60,'primal_feasibility_tolerance':1e-9})
        record=dict(section=name,status=result.message,pins=len(z.keys()&desired.keys()))
        out['attempts'].append(record)
        outpath.write_text(json.dumps(out,indent=2)+'\n')
        print(record,flush=True)
        if not result.success: continue
        exact=rational_solution(rows,box,result.x)
        record['exact']=exact is not None
        if exact:
            assignment=[[k,str(step[k]*exact[j])] for k,j in z.items()]
            proof=dict(assignment=assignment,marginals=[[c,str(x),str(exact[j])] for (c,x),j in marg.items() if exact[j]],
                       cells=[[c,s,str(x),str(y),str(exact[j])] for (c,s,x,y),j in cells.items() if exact[j]])
            cert=outpath.with_suffix('.json.gz')
            cert.write_bytes(gzip.compress(json.dumps(proof,separators=(',',':')).encode(),mtime=0))
            out['certificate']=cert.name
            record['positive_cells']=len(proof['cells'])
        outpath.write_text(json.dumps(out,indent=2)+'\n')
        if exact: break


if __name__=='__main__':
    main()
