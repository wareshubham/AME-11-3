"""Exact simplex completion audit with the complementary five-site Gram."""
from fractions import Fraction
from itertools import permutations
from math import comb
from cross_sign_complementary_overlaps import complementary_entry, overlap_table, swap_probability


def simplex(gram, order):
    matrix = [row.copy() for row in gram]
    atoms = []
    for index in order:
        column = matrix[index]
        pivot = column[index]
        if pivot <= 0 or min(column) < 0:
            return None
        total = sum(column)
        atoms.append((total**2/pivot, [v/total for v in column]))
        matrix = [[value-column[i]*column[j]/pivot for j,value in enumerate(row)]
                  for i,row in enumerate(matrix)]
    for i,row in enumerate(gram):
        for j,value in enumerate(row):
            assert sum(m*x[i]*x[j] for m,x in atoms) == value
    return atoms


def integer_positive(a,b,c):
    if not a:
        return not b and c>=0
    assert a>0
    j = (-b)//(2*a)
    return min(a*k*k+b*k+c for k in (j,j+1)) >= 0


def counts_pass(atoms, ranks, H):
    for mask in range(1,(1<<len(ranks))-1):
        cols = [i for i in range(len(ranks)) if mask>>i & 1]
        rank = sum(ranks[i] for i in cols)
        lo,hi = max(0,H-sum(ranks)+rank),min(rank,H)
        vals = [(m,sum(x[i] for i in cols)) for m,x in atoms]
        t,u,v = (sum(m*y**k for m,y in vals) for k in (1,2,3))
        e2 = t*t+t-u
        e3 = t**3+3*t*(t-u)+t-3*u+2*v
        if not integer_positive(t-lo,-2*e2+(1+2*lo)*t-lo,e3-(1+lo)*e2+lo*t):
            return False
        if not integer_positive(hi-t,2*e2-(1+2*hi)*t+hi,-e3+(1+hi)*e2-hi*t):
            return False
    return True


if __name__ == "__main__":
    table = overlap_table(5)
    for h in range(6):
        layers = list(range(h%2,7,2))
        words = [[a for a in range(64) if a.bit_count()==i] for i in layers]
        gram = [[sum((complementary_entry(table,h,a,b) for a in left for b in right),Fraction())*3**20
                 for right in words] for left in words]
        for i,row in zip(layers,gram):
            assert sum(row)==comb(6,i)*swap_probability(i+h)*3**10
        ranks = [comb(6,i)*6**(6-i)*3**i for i in layers]
        success = []
        for order in permutations(range(len(layers))):
            atoms = simplex(gram,order)
            if atoms and counts_pass(atoms,ranks,6**(5-h)*3**h):
                success.append(tuple(layers[i] for i in order))
        print(h,len(success),success[:1],flush=True)
