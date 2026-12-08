"""Exact Schur complements for partial-swap orbits at a three-copy boundary."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, combinations_with_replacement, islice, product
import json
from math import comb, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPLIT = HERE.parent / 'six-copy-split-cones'
spec = spec_from_file_location('split_driver', SPLIT / 'check.py')
split = module_from_spec(spec)
spec.loader.exec_module(split)
from search import backgrounds, relation, group, reduce_word, four_qutrit_value


def partitions(n):
    return [v for v in combinations_with_replacement(range(n+1),3) if sum(v)==n]


def profiles(sizes):
    return [s for s in product(*(range(n+1) for n in sizes))
            if s<=tuple(n-t for n,t in zip(sizes,s))]


def wires(sizes, swaps):
    out = []
    for last,(n,s) in enumerate(zip(sizes,swaps)):
        a,b = [i for i in range(3) if i!=last]
        out.extend([group(3)[1][b,a,last]]*s + [group(3)[1][a,b,last]]*(n-s))
    return tuple(out)


@cache
def distances(n,s,t):
    return tuple((s+t-2*j,comb(s,j)*comb(n-s,t-j))
                 for j in range(max(0,t-(n-s)),min(s,t)+1))


def purity(n,j):
    return Q(1,3**min(j,n-j))


def norm(sizes):
    n=sum(sizes)
    return Q(1,3**min(n,2*(n-max(sizes))))


def kernel(sizes,s,t):
    n = sum(sizes)
    denom = prod(comb(m,j) for m,j in zip(sizes,t))
    counts = Counter()
    for ds in product(*(distances(m,i,j) for m,i,j in zip(sizes,s,t))):
        counts[sum(d for d,w in ds)] += prod(w for d,w in ds)
    assert sum(counts.values())==denom
    return sum(w*purity(n,d) for d,w in counts.items())/denom


def walsh(n):
    out = []
    for weight in range(n+1):
        value = sum((-1)**j*comb(weight,j)*comb(n-weight,r)*purity(n,j+r)
                    for j in range(weight+1) for r in range(n-weight+1))
        assert value>=0 and (weight%2==0 or value==0)
        out.append(str(value))
    return out


def schur(matrix, indices, values, b):
    """Compute b - z^t K^{-1} z by exact symmetric elimination."""
    table=[[matrix[i][j] for j in indices]+[values[i]] for i in indices]
    table.append([values[i] for i in indices]+[b])
    for i in range(len(indices)):
        pivot=table[i][i]
        if not pivot:
            # A zero-norm residual vector must have zero overlap with v.
            assert all(entry==0 for entry in table[i][i:])
            continue
        assert pivot>0
        for j in range(i+1,len(table)):
            multiple=table[j][i]/pivot
            if multiple:
                for k in range(j,len(table)):
                    table[j][k] -= multiple*table[i][k]
                    table[k][j] = table[j][k]
    return table[-1][-1]


def load_assignment():
    rows=[r for bg,b in islice(backgrounds(113006),30000) if (r:=relation(bg,b))]
    keys=sorted(set().union(*rows)-{()})
    old=split.ref.load_assignment(split.ref.ORDER/'assignment.json.gz',keys)
    centers=[x for k in range(3,7)
             for x in islice((z for z in keys if z[0]==k and old.get(z,0)),20)]
    diagonals={key for z in centers for _,l,r in split.splits(z) for key,e in (l,r)}
    keys+=sorted(diagonals-set(keys)-{()})
    path=SPLIT/'assignment.json.gz'
    assert len(keys)==64568 and sha256(path.read_bytes()).hexdigest()==json.loads(
        (SPLIT/'result.json').read_text())['witness_sha256']
    return set(keys)|{()},split.ref.load_assignment(path,keys)


def explicit_minor(sizes, prof, indices, vals):
    n,b=sum(sizes),norm(sizes)
    for ii,i in enumerate(indices):
        s=prof[i]
        for j in indices[ii:]:
            t=prof[j]
            x,y=vals[i],vals[j]
            if max(x*x,y*y)>b:
                continue
            for hits in product(*(range(max(0,u+v-m),min(u,v)+1)
                                  for m,u,v in zip(sizes,s,t))):
                d=sum(s)+sum(t)-2*sum(hits)
                q=purity(n,d)
                det=b*(1-q*q)-x*x-y*y+2*q*x*y
                if det<0:
                    return dict(sizes=sizes,s=s,t=t,intersection=hits,
                                entries=list(map(str,[q,x,y,b])),det=str(det))


def analyze(sizes,known,values,control=False):
    prof=profiles(sizes)
    nodes=[reduce_word(3,tuple(sorted(wires(sizes,s)))) for s in prof]
    matrix=[[kernel(sizes,s,t) for t in prof] for s in prof]
    assert matrix==list(map(list,zip(*matrix)))
    fixed=[i for i,(z,e) in enumerate(nodes) if not z]
    available=[i for i,(z,e) in enumerate(nodes) if z in known]
    vals={i:values.get(nodes[i][0],0)/Q(3**nodes[i][1]) for i in available}
    if control:
        available=list(range(len(prof)))
        vals={i:four_qutrit_value(3,wires(sizes,s)) for i,s in enumerate(prof)}
        word=wires(sizes,prof[0])
        # The opposite half consists of ket 2 and all three bras.
        double=tuple(split.doubled_site(3,p,0b111100) for p in word)
        assert four_qutrit_value(4,double)==norm(sizes)
        assert all(vals[i]==Q(1,3**nodes[i][1]) for i in fixed)
    b=norm(sizes)
    gf=schur(matrix,fixed,vals,b)
    ga=schur(matrix,available,vals,b)
    if control:
        assert ga>=0 and gf>=ga
    return dict(sizes=sizes,profiles=len(prof),forced=len(fixed),available=len(available),
                distinct_terminals=len({t for t,e in nodes if t}),norm=str(b),
                forced_gap=str(gf),assignment_gap=str(ga),
                minor=explicit_minor(sizes,prof,available,vals) if ga<0 else None)


def main():
    for sizes in partitions(4):
        analyze(sizes,{()},{():Q(1)},True)
    known,values=load_assignment()
    results=[analyze(sizes,known,values) for sizes in partitions(11)]
    print(json.dumps(dict(walsh_eigenvalues=walsh(11),partitions=results),indent=2))


if __name__=='__main__':
    main()
