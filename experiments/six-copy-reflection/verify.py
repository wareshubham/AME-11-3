"""Replay the reflection cuts, closures and rational assignments without an optimizer."""
from fractions import Fraction
from functools import cache
import gzip
from itertools import islice, permutations
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1] / 'handovers/six-copy-contractions'))
from search import backgrounds, relation


@cache
def group(k):
    return list(permutations(range(k)))


@cache
def site_mirrors(k, p):
    # Canonical words contain an identity site. Any common mirror f must
    # therefore itself be an involution in these labels.
    out = {}
    for idx,f in enumerate(group(k)):
        if any(f[f[i]]!=i for i in range(k)): continue
        q = [f[j] for j in group(k)[p]]
        if any(q[q[i]]!=i for i in range(k)): continue
        out[idx] = frozenset((i,j) for i,j in enumerate(q) if i<j)
    return out


@cache
def side(k, links):
    return min(((mask.bit_count(),mask) for mask in range(1<<k)
                if 2*mask.bit_count()>=k and all(
                    ((mask>>i)^(mask>>j))&1 for i,j in links)),default=None)


def find_cut(key):
    k,w = key
    assert 0 in w
    tables = [site_mirrors(k,p) for p in set(w)]
    choices = set(tables[0]).intersection(*tables[1:])
    candidates = []
    for f in choices:
        links = frozenset().union(*(table[f] for table in tables))
        color = side(k,links)
        if color: candidates.append((color[0],f,color[1]))
    if candidates:
        _,f,mask = min(candidates)
        return f,mask


@cache
def canonical(k, w):
    choices = []
    perms = group(k)
    for l in perms:
        for r in perms:
            images = [tuple(l[p[r[i]]] for i in range(k)) for p in w]
            choices.append(tuple(sorted(perms.index(p) for p in images)))
            choices.append(tuple(sorted(perms.index(tuple(p.index(i) for i in range(k))) for p in images)))
    return (k,min(choices))


def contract(network,k):
    e = 0
    while k:
        pair = next(((i,j) for i in reversed(range(k)) for j in reversed(range(k))
                     if sum(p[i]==j for p in network)*2>=len(network)),None)
        if pair is None:
            return canonical(k,tuple(sorted(network))),e
        i,j = pair
        e += sum(p[i]!=j for p in network)
        new = []
        for p in network:
            targets = [p[i] if dest==j else dest for src,dest in enumerate(p) if src!=i]
            new.append(tuple(x-(x>j) for x in targets))
        k -= 1
        network = new
    return (),e


def closure_terms(key,cut):
    k,w = key
    f = group(k)[cut[0]]
    A = [i for i in range(k) if cut[1]>>i & 1]
    a = len(A)
    if a>4: return set()
    received = [f[j] for j in range(k) if j not in A]
    terms = set()
    for order in group(a):
        network = []
        L = 0
        for idx in w:
            p = group(k)[idx]
            internal = {x:received.index(p[x]) for x in A if p[x] in received}
            L += len(received)-len(internal)
            free = iter(y for y in order if y not in internal.values())
            network.append(tuple(internal[x] if x in internal else next(free) for x in A))
        t,e=contract(network,a)
        terms.add((t,e,L))
    return terms


def load(path,keys):
    with gzip.open(path,'rt') as source:
        entries=json.load(source)
    out={():Fraction(1)}
    for i,v in entries:
        assert type(i) is int and 0<=i<len(keys) and keys[i] not in out
        out[keys[i]]=Fraction(v)
    return out


def main():
    report=json.loads((HERE/'result.json').read_text())
    rows=[row for bg,b in islice(backgrounds(113006),30000) if (row:=relation(bg,b))]
    keys=sorted(set().union(*rows)-{()})
    old=load(HERE.parent/'six-copy-order-bounds/assignment.json.gz',keys)
    terms={}
    for key in keys:
        cut=find_cut(key)
        if cut:
            terms[key]=closure_terms(key,cut)
    assert len(terms)==report['square_count']
    assert sum(map(len,terms.values()))==report['closure_count']
    known=set(keys) | {()}
    assert all(t in known for ts in terms.values() for t,e,L in ts)
    def counts(values):
        sign=sum(values.get(k,0)<0 for k in terms)
        fails=sum(values.get(t,0)**2 > values.get(k,0)*3**(L+2*e)
                  for k,ts in terms.items() for t,e,L in ts)
        return sign,fails
    assert counts(old)==(report['baseline_negative_squares'],report['baseline_failed_closures_on_assigned_inputs'])
    result=dict(squares=len(terms),closures=sum(map(len,terms.values())),old_violations=counts(old))
    if report.get('exact_assignment'):
        new=load(HERE/'assignment.json.gz',keys)
        assert counts(new)==(0,0)
        assert all(sum(v*new.get(k,0) for k,v in row.items())==0 for row in rows)
        data='\n'.join(' '.join(map(str,(k,len(w),*w))) for k,w in keys)+'\n'
        run=subprocess.run([sys.argv[1]],input=data,text=True,check=True,capture_output=True)
        exponents=list(map(int,run.stdout.splitlines()))
        assert len(exponents)==len(keys)
        assert all(new.get(k,0)**2*3**e<=1 for k,e in zip(keys,exponents))
        result.update(checked_rows=30000,checked_radii=len(keys),new_violations=counts(new))
    print(json.dumps(result))


if __name__=='__main__':
    main()
