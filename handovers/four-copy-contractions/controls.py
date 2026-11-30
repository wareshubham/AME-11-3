"""Compare diagram reductions to direct rational tensor contractions."""
from fractions import Fraction
from itertools import product
from random import Random
from search import contract, group, relation

def direct(support,k,word):
    rows=set(support)
    total=0
    for ket in product(support,repeat=k):
        bra=[[0]*len(word) for _ in range(k)]
        for j,p in enumerate(word):
            for a,b in enumerate(group(k)[p]):
                bra[b][j]=ket[a][j]
        total+=all(tuple(v) in rows for v in bra)
    return Fraction(total,len(rows)**k)

rng=Random(303)
for d,support in [(2,[(i,i,i) for i in range(2)]),
                  (3,[(a,b,(a+b)%3,(a+2*b)%3) for a,b in product(range(3),repeat=2)])]:
    k=d+1
    n=len(support[0])
    for sample in range(8):
        word=tuple(rng.randrange(len(group(k))) for _ in range(n))
        key,factor=contract(d,k,tuple(sorted(word)))
        expected=factor*direct(support,*key) if key else factor
        assert expected==direct(support,k,word)
        row=relation(d,word[:-1])
        assert sum(v*(direct(support,*key) if key else 1) for key,v in row.items())==0
    print(f"Direct tensor and antisymmetrizer checks passed for AME({n},{d})")
