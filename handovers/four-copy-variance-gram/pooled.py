"""Pooled antisymmetric Gram constraints in the raw four-copy count order."""
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb, sqrt

from four_copy_pair_moments import model


@cache
def entries():
    counts = model()[0]
    blocks = []
    for k in range(6, 11):
        m = 11-k
        probabilities = []
        for a in range(m):
            size = k+a
            probabilities.append(sum(Fraction((-1)**j*comb(size,j), 3**min(j,11-j))
                                     for j in range(size+1)) / 2**size)
        terms = []
        for index, (n, (_, pm, mp, mm)) in enumerate(counts):
            if mm < k:
                continue
            sign_sum = sum((-1)**j * comb(n[8],j) * comb(n[5],k-j) for j in range(k+1))
            if sign_sum:
                terms.append((index, sign_sum, mm+mp-k, mm+pm-k))
        block = []
        for b in range(m):
            for a in range(b+1):
                divisor = comb(11,k)*comb(m,a)*comb(m,b)
                row = {}
                for index, h, r, s in terms:
                    numerator = h*(comb(r,a)*comb(s,b)+comb(r,b)*comb(s,a))
                    if numerator:
                        row[index] = Fraction(numerator, 2*divisor)
                center = probabilities[a]*probabilities[b]/3**k
                block.append((a,b,row,center))
        blocks.append((m,block))
    return blocks


def replay(weights):
    from sympy import zeros
    zeros_per_size = []
    for m, block in entries():
        matrix = zeros(m)
        for a,b,row,center in block:
            value = sum(weights.get(i,0)*v for i,v in row.items())-center
            matrix[a,b] = matrix[b,a] = value
        zero_count = 0
        for size in range(1,m+1):
            for subset in combinations(range(m),size):
                minor = matrix.extract(subset,subset).det()
                if minor < 0:
                    raise ValueError(f"Negative pooled principal minor: k={11-m}, subset={subset}")
                zero_count += int(minor == 0)
        zeros_per_size.append(zero_count)
    return zeros_per_size


def install(gram, make_entries=entries, verify=replay, field="pooled_zero_minors"):
    original_blocks = gram.conic_blocks
    original_report = gram.exact_report

    def with_pooled(overlaps, seed, columns, **kwargs):
        from scipy.sparse import vstack
        base, targets, margins, orders = original_blocks(overlaps, seed, columns, **kwargs)
        rows = []
        for m, block in make_entries():
            orders.append(m)
            scale = float(block[0][3])
            for a,b,row,center in block:
                factor = (1 if a == b else sqrt(2))/scale
                rows.append({i:-factor*float(v) for i,v in row.items()})
                targets.append(-factor*float(center))
                margins.append(int(a == b))
        return vstack((base,gram.sparse_rows(rows,columns)), format="csc"), targets, margins, orders

    def with_replay(certificate, *args, **kwargs):
        report = original_report(certificate,*args,**kwargs)
        weights = {int(i):Fraction(w) for i,w in certificate["weights"]}
        report[field] = verify(weights)
        return report

    gram.conic_blocks = with_pooled
    gram.exact_report = with_replay
