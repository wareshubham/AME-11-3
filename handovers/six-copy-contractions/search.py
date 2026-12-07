"""Find sparse exact contradictions with two spectator wires at a qutrit antisymmetrizer."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, islice
from pathlib import Path
from random import Random

import numpy as np


@lru_cache(None)
def group(k):
    perms = list(permutations(range(k)))
    index = {p:i for i,p in enumerate(perms)}
    mul = np.array([[index[tuple(p[j] for j in r)] for r in perms] for p in perms],
                   dtype=np.int16)
    inv = np.argmin(mul,axis=1)
    ids = np.arange(len(perms))
    conjugate = mul[mul[ids[:,None],ids],inv[:,None]]
    return perms,index,mul,inv,conjugate


@lru_cache(12000)
def normal(k,word):
    _,_,mul,inv,conjugate = group(k)
    counts = Counter(word)
    best = None
    for anchor,freq in counts.items():
        if freq != max(counts.values()):
            continue
        shifted = mul[inv[anchor],list(word)]
        for seq in (shifted,inv[shifted]):
            rows = np.sort(conjugate[:,seq],axis=1)
            i = np.lexsort(rows.T[::-1])[0]
            candidate = tuple(map(int,rows[i]))
            if best is None or candidate<best:
                best = candidate
    return best


@lru_cache(60000)
def reduce_word(k,word):
    """Return terminal real moment and exponent of the exact factor 3^(-e)."""
    if not k:
        return (),0
    perms = group(k)[0]
    seq = [perms[i] for i in word]
    for ket in range(k):
        bra,m = Counter(p[ket] for p in seq).most_common(1)[0]
        if 2*m < len(word):
            continue
        idx = group(k-1)[1]
        small = []
        for p in seq:
            splice = [p[ket] if x==bra else x for i,x in enumerate(p) if i!=ket]
            small.append(idx[tuple(x-int(x>bra) for x in splice)])
        key,e = reduce_word(k-1,tuple(sorted(small)))
        return key,e+len(word)-m
    return (k,normal(k,word)),0


@lru_cache(None)
def signed_insertions(dimension):
    idx = group(6)[1]
    active = dimension + 1
    fixed = tuple(range(active, 6))
    return [(idx[p + fixed], (-1)**sum(i > j for i, j in combinations(p, 2)))
            for p in permutations(range(active))]


def relation(background, base, dimension=3, clear_denominators=True):
    mul = group(6)[2]
    terms = []
    for p,sign in signed_insertions(dimension):
        key,e = reduce_word(6,tuple(sorted((*background,int(mul[base,p])))))
        terms.append((key,e,sign))
    scale = max(e for _,e,_ in terms) if clear_denominators else 0
    row = Counter()
    for key,e,sign in terms:
        row[key] += sign * Fraction(dimension)**(scale-e)
    return {k:Fraction(v) for k,v in row.items() if v}


def add(row,other,factor):
    for k,v in other.items():
        value = row.get(k,0)+factor*v
        if value:
            row[k]=value
        else:
            row.pop(k,None)


def verify(terms):
    total = {}
    for background,base,coefficient in terms:
        if (len(background)!=10 or any(type(i)!=int or not 0<=i<720 for i in [*background,base])):
            raise ValueError("Invalid six-wire term")
        add(total,relation(background,base),Fraction(coefficient))
    if set(total)!={()}:
        raise ValueError("Expected a nonzero constant only")
    return total[()]


def backgrounds(seed):
    rng = Random(seed)
    _, index, _, inv, conjugate = group(6)
    quartets = list(combinations(range(6), 4))
    relabel = [inv[index[q + tuple(x for x in range(6) if x not in q)]] for q in quartets]
    nearby = [i for p, i in index.items() if 2 <= sum(x != y for x,y in enumerate(p)) <= 4]
    family = 0
    while True:
        size = 2 + (family + 2) % 4
        pool = nearby if family % 2 == 0 else range(1, 720)
        types = [0, *rng.sample(pool, size - 1)]
        diagram = types + rng.choices(types, k=11-size)
        rng.shuffle(relabel)
        for base in types:
            others = list(diagram)
            others.remove(base)
            for r in relabel:
                # Conjugate all site permutations so the selected quartet
                # becomes the first four ket labels in signed_insertions().
                yield sorted(map(int, conjugate[r, others])), int(conjugate[r, base])
                independent = [0, *rng.sample(range(1, 720), rng.randrange(1, 5))]
                background = independent + rng.choices(independent, k=10-len(independent))
                yield sorted(background), rng.randrange(720)
        family += 1


def search(limit, seed, path):
    pivots, history = {}, []
    nonzero = constant_rows = six_wire_rows = 0
    for step, (background, base) in enumerate(islice(backgrounds(seed), limit), 1):
        row = relation(background, base)
        nonzero += bool(row)
        constant_rows += () in row
        six_wire_rows += any(key and key[0] == 6 for key in row)
        parents = []
        while row:
            key = max(row)
            if key==():
                needed = {len(history):Fraction(1)}
                records = history+[(background,base,parents,1)]
                terms = []
                for i in reversed(range(len(records))):
                    if not needed.get(i):
                        continue
                    bg,b,dependencies,scale = records[i]
                    c = needed[i]/scale
                    terms.append([bg,b,str(c)])
                    for j,mult in dependencies:
                        needed[j]=needed.get(j,0)+c*mult
                const = verify(terms)
                if const != row[()]:
                    raise ArithmeticError("Back substitution did not recover the pivot residual")
                path.write_text(json.dumps(dict(status="candidate",constant=str(const),terms=terms,
                                                rows=step,seed=seed)))
                return
            if key not in pivots:
                scale = row[key]
                pivots[key]=(len(history),{k:v/scale for k,v in row.items()})
                history.append((background,base,parents,scale))
                break
            j,unit = pivots[key]
            mult = -row[key]
            parents.append((j,mult))
            add(row,unit,mult)
        if step % 250 == 0:
            print(step, "rows,", len(history), "pivots,", constant_rows, "with constants,",
                  six_wire_rows, "with six-wire terms", flush=True)
    path.write_text(json.dumps(dict(status="no_certificate",rows=limit,seed=seed,
                                    nonzero=nonzero,pivots=len(history),
                                    constant_rows=constant_rows,six_wire_rows=six_wire_rows)))


def ghz(k,word):
    # Three-site GHZ: every connected ket/bra component has one free trit.
    parts = [{j} for j in range(2*k)]
    for j in word:
        for a,b in enumerate(group(k)[0][j]):
            left = next(x for x in parts if a in x)
            right = next(x for x in parts if k+b in x)
            if left is not right:
                left.update(right)
                parts.remove(right)
    return Fraction(3)**(len(parts)-k)


def four_qutrit_value(k, word):
    # Each ket and each bra has its own message (x,y) in the ternary field.
    # A wire equates one linear form from a ket with one from a bra.
    forms = ((1, 0), (0, 1), (1, 1), (1, 2))
    matrix = np.zeros((4*k, 4*k), dtype=int)
    for site, (wire, form) in enumerate(zip(word, forms)):
        for a, b in enumerate(group(k)[0][wire]):
            row = matrix[site*k + a]
            row[2*a:2*a+2] = form
            row[2*(k+b):2*(k+b)+2] = tuple(-v for v in form)
    matrix %= 3
    rank = 0
    for col in range(4*k):
        indices = np.flatnonzero(matrix[rank:, col])
        if not len(indices):
            continue
        pivot = rank + indices[0]
        matrix[[rank, pivot]] = matrix[[pivot, rank]]
        matrix[rank] = matrix[rank] * matrix[rank, col] % 3
        lower = matrix[rank+1:]
        lower[:] = (lower - lower[:, col, None] * matrix[rank]) % 3
        rank += 1
    return Fraction(3)**(2*k - rank)


@lru_cache(None)
def site_average(k, word):
    return sum(four_qutrit_value(k, order) for order in permutations(word)) / 24


def control():
    rng = Random(113006)
    for _ in range(30):
        word = tuple(sorted(rng.choices(range(720),k=3)))
        key,e = reduce_word(6,word)
        assert (ghz(*key) if key else 1)*Fraction(1,3)**e == ghz(6,word)
        row = relation(word[:2],word[-1])
        assert sum(v*(ghz(*k) if k else 1) for k,v in row.items())==0
    # Reindex, invert, and reorder a nontrivial terminal-style word.
    _,_,mul,inv,_ = group(6)
    for _ in range(10):
        word = tuple(rng.choices(range(720),k=11))
        alt = inv[mul[rng.randrange(720),mul[list(word),rng.randrange(720)]]]
        assert normal(6,tuple(sorted(word)))==normal(6,tuple(sorted(map(int,alt))))
    for _ in range(4):
        word = tuple(sorted(rng.choices(range(720), k=4)))
        key, e = reduce_word(6, word)
        after = site_average(*key) if key else 1
        assert site_average(6, word) == after * Fraction(1, 3)**e
        row = relation(word[:3], word[-1])
        assert sum(v*(site_average(*key) if key else 1) for key, v in row.items()) == 0

    # Embed the known four-qubit A3 contradiction on three active wires.
    # All permutations fix the remaining three ket/bra pairs.
    small = group(3)[0]
    embedded = [group(6)[1][small[i] + (3, 4, 5)] for i in (0, 3, 4)]
    row = relation(embedded, 0, dimension=2, clear_denominators=False)
    assert row == {(): Fraction(-3, 16)}
    print("Four-qutrit tensor controls passed; recovered four-qubit constant -3/16.")
    print("GHZ contractions, signed sums and relabeling controls passed.")


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--control",action="store_true")
    parser.add_argument("--verify",type=Path)
    parser.add_argument("--rows",type=int,default=30000)
    parser.add_argument("--seed",type=int,default=113006)
    parser.add_argument("--out",type=Path,default=Path("return.json"))
    args=parser.parse_args()
    if args.control:
        control()
    elif args.verify:
        record = json.loads(args.verify.read_text())
        constant = verify(record["terms"])
        if record["status"] != "candidate" or constant != Fraction(record["constant"]):
            raise ValueError("Replayed constant differs from the candidate claim")
        print("Replayed constant:", constant)
    else:
        search(args.rows,args.seed,args.out)
