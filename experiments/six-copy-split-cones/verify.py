"""Solver-free replay of each vertex split with original/reflected wire labels."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, islice
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
REFL=HERE.parent/'six-copy-reflection'
sys.path.insert(0,str(REFL))
import verify as reflection
from search import backgrounds, group, reduce_word, relation


@cache
def reflected_site(k, idx, left, right):
    # Domain: original kets then reflected bras. Codomain: original bras
    # then reflected kets. Boundary edges connect a vertex to its own copy.
    p=group(k)[0][idx]
    dest=[]
    for i in left:
        j=p[i]
        dest.append(right.index(j) if j in right else len(right)+left.index(i))
    for j in right:
        i=p.index(j)
        dest.append(len(right)+left.index(i) if i in left else right.index(j))
    return group(len(dest))[1][tuple(dest)]


def double(key, vertices):
    k,w=key
    left=tuple(sorted((i for i in vertices if i<k),reverse=True))
    right=tuple(sorted((j-k for j in vertices if j>=k),reverse=True))
    return reduce_word(len(vertices),tuple(sorted(reflected_site(k,p,left,right) for p in w)))


def main():
    report=json.loads((HERE/'result.json').read_text())
    rows=[r for bg,b in islice(backgrounds(113006),30000) if (r:=relation(bg,b))]
    keys=sorted(set().union(*rows)-{()})
    known=set(keys)|{()}
    old=reflection.load(REFL.parent/'six-copy-order-bounds/assignment.json.gz',keys)
    last=reflection.load(REFL/'assignment.json.gz',keys)
    centers=[]
    for k in range(3,7):
        centers.extend([z for z in keys if z[0]==k and old.get(z,0)][:20])
    records=[]
    for z in centers:
        k=z[0]
        universe=set(range(2*k))
        for size in range(max(1,2*k-6),min(6,2*k-1)+1):
            for tail in combinations(range(1,2*k),size-1):
                part={0,*tail}
                records.append((z,double(z,part),double(z,universe-part)))
    assert len(records)==report['counts']['splits']
    diagkeys={key for z,l,r in records for key,e in (l,r)}
    missing=sorted(diagkeys-known)
    assert len(missing)==report['extra_coordinates']
    stats=Counter()
    for z,(a,e),(b,f) in records:
        for key in (a,b):
            if key in known:
                stats['available_diagonals'] += 1
                stats['old_negative_diagonal'] += old.get(key,0)<0
                stats['current_negative_diagonal'] += last.get(key,0)<0
        if a in known and b in known:
            stats['available_determinants']+=1
            for name,v in [('old',old),('current',last)]:
                if v.get(z,0)**2*3**(e+f)>v.get(a,0)*v.get(b,0):
                    stats[name+'_negative_determinant']+=1
    assert {**dict(stats),'splits':len(records)}==report['counts']
    # Independently contract both raw networks of the archived counterexample.
    example=report['first_failure']
    k,w=example['center']
    z=k,tuple(w)
    mask=example['mask']
    values=[]
    for bit in (1,0):
        left=tuple(i for i in range(k) if (mask>>i)&1==bit)
        right=tuple(j for j in range(k) if (mask>>(k+j))&1==bit)
        n=len(left)+len(right)
        network=[reflection.group(n)[reflected_site(k,p,left,right)] for p in w]
        t,e=reflection.contract(network,n)
        values.append(last.get(t,0)/F(3**e))
    delta=values[0]*values[1]-last.get(z,0)**2
    assert delta<0 and delta==F(example['determinant'])
    out=dict(splits=len(records),baseline_audit=dict(stats),example_determinant=str(delta),
             example_entries=list(map(str,[values[0],last.get(z,0),values[1]])))
    if report.get('exact_feasible'):
        allkeys=keys+missing
        v=reflection.load(HERE/'assignment.json.gz',allkeys)
        for z,(a,e),(b,f) in records:
            aa,bb=v.get(a,0),v.get(b,0)
            assert min(aa,bb)>=0 and v.get(z,0)**2*3**(e+f)<=aa*bb
        assert all(sum(x*v.get(k,0) for k,x in row.items())==0 for row in rows)
        squares=closures=0
        for k in keys:
            cut=reflection.find_cut(k)
            if cut:
                squares+=1
                assert v.get(k,0)>=0
                for t,e,L in reflection.closure_terms(k,cut):
                    closures+=1
                    assert v.get(t,0)**2<=v.get(k,0)*3**(L+2*e)
        assert (squares,closures)==(284,445)
        data='\n'.join(' '.join(map(str,(k,len(w),*w))) for k,w in allkeys)+'\n'
        p=subprocess.run([sys.argv[1]],input=data,text=True,capture_output=True,check=True)
        powers=list(map(int,p.stdout.splitlines()))
        assert len(allkeys)==len(powers)
        assert all(v.get(k,0)**2*3**e<=1 for k,e in zip(allkeys,powers))
        out.update(checked_equations=30000,checked_radii=len(allkeys),checked_squares=squares,
                   checked_closures=closures,negative_diagonals=0,negative_determinants=0)
    print(json.dumps(out))


if __name__=='__main__':
    main()
