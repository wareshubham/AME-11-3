"""Four-copy Gram of centered operators with every extra sign specified."""
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod

from four_copy_pair_moments import model


@cache
def minus_probability(size):
    return sum(Fraction((-1)**j * comb(size, j), 3**min(j, 11-j))
               for j in range(size+1)) / 2**size


@cache
def word_probability(minuses):
    remaining = 11-minuses
    return sum((-1)**j * comb(remaining, j) * minus_probability(minuses+j)
               for j in range(remaining+1))


@cache
def entries():
    blocks = []
    for k in range(6, 11):
        m = 11-k
        masks = [v for v in range(2**m) if (k+v.bit_count()) % 2 == 0]
        profiles = {}
        for i, (n, (pp, pm, mp, mm)) in enumerate(model()[0]):
            if mm < k:
                continue
            signed = sum((-1)**j * comb(n[8], j) * comb(n[5], k-j) for j in range(k+1))
            if signed:
                sizes = (pp, pm, mp, mm-k)
                denominator = comb(11,k) * factorial(m) // prod(factorial(v) for v in sizes)
                profiles.setdefault(sizes, {})[i] = Fraction(signed, denominator)
        block = []
        for b, right in enumerate(masks):
            for a, left in enumerate(masks[:b+1]):
                sizes = (m-(left|right).bit_count(), (right & ~left).bit_count(),
                         (left & ~right).bit_count(), (left & right).bit_count())
                row = profiles.get(sizes, {})
                reverse = profiles.get((sizes[0], sizes[2], sizes[1], sizes[3]), {})
                symmetric = {i:(row.get(i,0)+reverse.get(i,0))/2 for i in row.keys() | reverse.keys()}
                center = word_probability(k+left.bit_count()) * word_probability(k+right.bit_count()) / 3**k
                block.append((a,b,symmetric,center))
        blocks.append((len(masks),block))
    return blocks


def ranks(weights):
    from sympy import zeros
    result = []
    for size, block in entries():
        matrix = zeros(size)
        for a,b,row,center in block:
            matrix[a,b] = matrix[b,a] = sum(weights.get(i,0)*x for i,x in row.items())-center
        rank = 0
        for j in range(size):
            pivot = matrix[j,j]
            if pivot < 0 or (pivot == 0 and any(matrix[j,j+1:])):
                raise ValueError("Indefinite exact-word Gram matrix")
            if pivot:
                rank += 1
                column = matrix[j+1:,j]
                matrix[j+1:,j+1:] -= column * column.T / pivot
        result.append(rank)
    return result
