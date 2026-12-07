"""Exact six-site retained-word Gram control on the archived completion."""
import gzip
import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
from sympy import Matrix
from four_copy_pair_moments import model, multinomial, swap_probability
from four_copy_conditioned_moments import signed_subset_count


def overlap_table(retained=6):
    counts = model()[0]
    with gzip.open("certificates/four_copy_full_gram_sdp.json.gz") as stream:
        weights = json.load(stream)["certificate"]["weights"]
    table = defaultdict(Fraction)
    for index, weight in weights:
        n, shape = counts[int(index)]
        plus, _, _, minus = shape
        for i in range(max(0, retained-plus), min(retained, minus)+1):
            numerator = (signed_subset_count(plus, n[1], retained-i)
                         * signed_subset_count(minus, n[8], i))
            denominator = multinomial(shape)*comb(plus, retained-i)*comb(minus, i)
            table[tuple(shape), i] += Fraction(weight)*numerator/denominator
    return table


def check(table, masks, layers):
    u, d = {}, {}
    for i in layers:
        purity = Fraction()
        for x in masks:
            for y in masks:
                b, c, t = x.bit_count(), y.bit_count(), (x & y).bit_count()
                purity += table[(11-i-b-c+t, c-t, b-t, i+t), i]
        u[i] = purity
        d[i] = sum(swap_probability(i+x.bit_count()) for x in masks)/3**10-purity
    if 0 in layers:
        edges = {(0,2): d[0]/15, (2,6): d[6]/15, (4,4): d[4]/14,
                 (2,2): (15*d[2]-d[0]-d[6])/210}
    else:
        edges = {(i,i): d[i]/(comb(6,i)-1) for i in layers}
    matrix = Matrix.zeros(len(layers))
    for a,i in enumerate(layers):
        n = comb(6,i)
        within = edges.get((i,i),0)
        assert n == 1 or u[i] >= within, (masks,i)
        matrix[a,a] = n*(u[i]+(n-1)*within)
        for b,j in enumerate(layers[:a]):
            matrix[a,b] = matrix[b,a] = n*comb(6,j)*edges.get((j,i),0)
    for x in masks:
        b = x.bit_count()
        traces = Matrix([comb(6,i)*swap_probability(i+b) for i in layers])
        matrix -= traces*traces.T / (6**(5-b)*3**b)
    assert matrix*Matrix.ones(len(layers),1) == Matrix.zeros(len(layers),1), masks
    for size in range(1, len(layers)+1):
        for subset in combinations(range(len(layers)),size):
            assert matrix.extract(subset,subset).det() >= 0, (masks,subset)


if __name__ == "__main__":
    table = overlap_table()
    for parity in (0,1):
        masks = [x for x in range(32) if x.bit_count()%2 == parity]
        profiles = {}
        for size in (1,2):
            for group in combinations(masks,size):
                shape = (tuple(sorted(x.bit_count() for x in group)),
                         (group[0] & group[-1]).bit_count())
                profiles.setdefault(shape,group)
        for group in profiles.values():
            check(table,group,list(range(parity,7,2)))
        print("parity",parity,"profiles",len(profiles),"labeled tests",len(masks)+comb(len(masks),2))
