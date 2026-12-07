"""Exact fractional-trace rows for a retained cut and an outside indicator."""
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb

from four_copy_pair_moments import swap_probability


@cache
def selections(parity, partial=False):
    layers = tuple(range(parity, 7, 2))
    sizes = tuple(comb(6,i) for i in layers)
    choices = [range(n+1) if partial else (0,n) for n in sizes]
    rows = []
    for k in product(*choices):
        complement = tuple(n-a for a,n in zip(k,sizes))
        if not any(k) or k > complement:
            continue
        coeff = {}
        for a,i in enumerate(layers):
            for b in range(a,len(layers)):
                crossings = k[a]*complement[b]
                if a != b:
                    crossings += k[b]*complement[a]
                if crossings:
                    coeff[i,layers[b]] = crossings
        rows.append((k,coeff))
    return rows


@cache
def bound(parity, k, outside_sizes):
    t = sum(v * 3**10 * swap_probability(i+b)
            for v,i in zip(k,range(parity,7,2)) for b in outside_sizes)
    fraction = t % 1
    return fraction*(1-fraction)/3**20


if __name__ == "__main__":
    rows = dict(selections(1))
    # Lexicographic complement convention retains the other two odd layers.
    k = (0,20,6)
    assert rows[k] == {(1,3):120,(1,5):36}
    assert bound(1,k,(1,)) == Fraction(1309,19042491875328)
    for parity in (0,1):
        for k,coeff in selections(parity,True):
            total = sum(k)
            assert sum(coeff.values()) == total*(32-total)
    print("Archived violation and all partial-layer edge totals verified.")
