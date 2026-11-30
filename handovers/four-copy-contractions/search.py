"""Exact antisymmetrizer identities for unrestricted AME tensors."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path


@lru_cache(None)
def group(k):
    return list(permutations(range(k)))


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def compose(p, q):
    return tuple(p[i] for i in q)


@lru_cache(None)
def relabel(k, anchor):
    g = group(k)
    index = {p:i for i,p in enumerate(g)}
    # Left and right relabelings with anchor mapped to the identity.
    tables = []
    for b in g:
        a = inverse(compose(g[anchor], b))
        tables.append(tuple(index[compose(a, compose(p,b))] for p in g))
    return tables


@lru_cache(maxsize=80000)
def canonical(k, word):
    counts = Counter(word)
    largest = max(counts.values())
    options = []
    for a, count in counts.items():
        if count == largest:
            for table in relabel(k,a):
                options.append(tuple(sorted(table[x] for x in word)))
    return min(options)


@lru_cache(maxsize=120000)
def contract(d, k, word):
    if not k:
        return (), Fraction(1)
    n = len(word)
    g = group(k)
    for a in range(k):
        edges = Counter(g[p][a] for p in word)
        for b,m in edges.items():
            if 2*m < n:
                continue
            # Contract ket a with bra b on their m shared sites. Flatness
            # replaces the other n-m legs by identity / d^(n-m).
            small = {p:i for i,p in enumerate(group(k-1))}
            def splice(p):
                remaining = [p[i] if p[i] != b else p[a] for i in range(k) if i != a]
                return small[tuple(j-(j>b) for j in remaining)]
            reduced = tuple(sorted(splice(g[p]) for p in word))
            key, factor = contract(d,k-1,reduced)
            return key, factor / d**(n-m)
    # Taking real parts identifies a network with its complex conjugate.
    rev = tuple(sorted(g.index(inverse(g[x])) for x in word))
    return (k,min(canonical(k,word),canonical(k,rev))), Fraction(1)


def relation(d, background):
    k = d+1
    row = Counter()
    for idx,p in enumerate(group(k)):
        parity = sum(a>b for a,b in combinations(p,2)) % 2
        key,factor = contract(d,k,tuple(sorted((*background,idx))))
        row[key] += (-1)**parity * factor
    return {key:v for key,v in row.items() if v}


def compositions(total, length):
    if length == 1:
        yield (total,)
    else:
        for i in range(1,total-length+2):
            for rest in compositions(total-i,length-1):
                yield (i,*rest)


def backgrounds(n,k,limit):
    # Global copy relabeling permits one background permutation to be identity.
    # Counts sorted in descending order choose identity as a most frequent
    # label. Other labels are enumerated in all multiplicity assignments.
    for size in range(1,limit+1):
        for counts in compositions(n-1,size):
            if counts[0] != max(counts):
                continue
            for tail in combinations(range(1,len(group(k))),size-1):
                yield tuple(p for p,c in zip((0,*tail),counts) for _ in range(c))


def add_scaled(target, source, scale):
    for key,value in source.items():
        new = target.get(key,0)+scale*value
        if new:
            target[key]=new
        else:
            target.pop(key,None)


def verify(d,n,terms):
    total = {}
    for word, coefficient in terms:
        if len(word)!=n-1 or any(not 0<=p<len(group(d+1)) for p in word):
            raise ValueError("Invalid local permutation pattern")
        add_scaled(total,relation(d,tuple(word)),Fraction(coefficient))
    if set(total)!={()}:
        raise ValueError("The purported contradiction did not reduce to a nonzero constant")
    return str(total[()])


def search(n,d,limit,output):
    pivots = {}
    history = []
    seen = set()
    for count,word in enumerate(backgrounds(n,d+1,limit),1):
        if count%1000==0:
            print(f"backgrounds={count} distinct={len(seen)} pivots={len(pivots)}",flush=True)
        signature = canonical(d+1,tuple(sorted(word)))
        if signature in seen:
            continue
        seen.add(signature)
        row = relation(d,word)
        parents = {}
        while row:
            # The constant is eliminated last. A nonzero constant alone
            # is precisely a rational inconsistency in these identities.
            key = max(row)
            if key == ():
                weights = {len(history):Fraction(1)}
                records = history + [(word,parents,Fraction(1))]
                for i in range(len(history),-1,-1):
                    weight = weights.get(i,0)
                    if weight:
                        deps, normalization = records[i][1:]
                        weights[i] = weight/normalization
                        add_scaled(weights,deps,weights[i])
                terms = [(records[i][0],str(w)) for i,w in weights.items() if w]
                constant=verify(d,n,terms)
                report=dict(status="candidate_contradiction",n=n,d=d,constant=constant,terms=terms)
                output.write_text(json.dumps(report))
                return
            if key not in pivots:
                scale=row[key]
                pivots[key]=(len(history),{j:v/scale for j,v in row.items()})
                history.append((word,parents,scale))
                break
            index,pivot=pivots[key]
            factor=-row[key]
            parents[index]=factor
            add_scaled(row,pivot,factor)
    output.write_text(json.dumps(dict(status="consistent_in_tested_system",n=n,d=d,
        background_support_limit=limit,distinct=len(seen),pivots=len(pivots)))+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sites",type=int,default=11)
    parser.add_argument("--dimension",type=int,choices=(2,3),default=3)
    parser.add_argument("--support",type=int,choices=range(1,11),default=4,
                        help="maximum distinct permutations on background sites")
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--verify",action="store_true")
    args=parser.parse_args()
    if args.verify:
        data=json.loads(args.out.read_text())
        print(verify(args.dimension,args.sites,data["terms"]))
    else:
        search(args.sites,args.dimension,args.support,args.out)
