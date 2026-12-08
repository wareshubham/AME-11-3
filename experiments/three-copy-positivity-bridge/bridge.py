"""Exact transforms between averaged permutation moments and signed Schur weights."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
sys.path.insert(0, str(EXP))
sys.path.insert(0, str(EXP.parent / "handovers/six-copy-contractions"))
from search import reduce_word
from three_copy_factorization import multinomial
from three_copy_ppt_sdp import signed_orbits

PERMS = list(permutations(range(3)))
ID, SWAP, CYCLE = PERMS[0], (1, 0, 2), (2, 0, 1)
POWERS = [12**i for i in range(6)]


def compose(a, b):
    return tuple(a[j] for j in b)


def units():
    """Six times the local matrix units in the permutation basis."""
    antisym = [(-1)**sum(a > b for i, a in enumerate(p) for b in p[i+1:]) for p in PERMS]
    tables = [[(i, s, 0) for i, s in enumerate(signs)] for signs in ([1]*6, antisym)]
    # ++, +-, -+, --. Swapping the two off-diagonal labels globally
    # transposes every matrix element and leaves the signed variables invariant.
    for charge, flip in ((1, False), (1, True), (-1, True), (-1, False)):
        p = ID
        column = []
        for k in range(3):
            perm = compose(SWAP, p) if flip else p
            column.append((PERMS.index(perm), 2, (-charge*k) % 3))
            p = compose(CYCLE, p)
        tables.append(column)
    return tables


def characters():
    """Tr(D(g) E) directly from the one- and two-dimensional S3 actions."""
    rows = {}
    power = ID
    for k in range(3):
        for flip in (False, True):
            p = compose(power, SWAP) if flip else power
            row = [(0, 1, 0), (1, (-1)**int(flip), 0)]
            for column, (i, j) in enumerate(((0, 0), (1, 0), (0, 1), (1, 1)), 2):
                if (i != j) == flip:
                    row.append((column, 1, (k*(1 if j == 0 else -1)) % 3))
            rows[PERMS.index(p)] = row
        power = compose(CYCLE, power)
    return [rows[i] for i in range(6)]


def expand_factors(counts, tables):
    """Expand six-variable local factors in Z[omega], using base 12 for exponents."""
    poly = {0: (1, 0)}
    for count, table in zip(counts, tables):
        for _ in range(count):
            nxt = {}
            for code, (a, b) in poly.items():
                phases = ((a, b), (-b, a-b), (b-a, -a))
                for label, sign, k in table:
                    addr = code + POWERS[label]
                    c, d = phases[k]
                    x, y = nxt.get(addr, (0, 0))
                    nxt[addr] = (x+sign*c, y+sign*d)
            poly = {code: val for code, val in nxt.items() if val != (0, 0)}
    return poly


def encode(counts):
    return sum(p*q for p, q in zip(POWERS, counts))


@cache
def transforms():
    reps, lookup = signed_orbits()
    reduction = {}
    for word in combinations_with_replacement(range(6), 11):
        reduction[sum(POWERS[i] for i in word)] = reduce_word(3, word)
    keys = sorted({k for k, e in reduction.values()})
    assert len(reduction) == 4368 and len(keys) == 25 and keys[0] == ()
    idx = {k: i for i, k in enumerate(keys)}
    # Accumulate integers at a common denominator until the last step.
    scale = max(e for _, e in reduction.values())
    terms = {addr: (idx[k], 3**(scale-e)) for addr, (k,e) in reduction.items()}
    inverse = []
    for counts in reps:
        real, imag = [0]*25, [0]*25
        for addr, (a, b) in expand_factors(counts, units()).items():
            j, f = terms[addr]
            real[j] += f*a
            imag[j] += f*b
        assert not any(imag)
        factor = Q(4*multinomial(counts), 6**11*3**scale)
        inverse.append([x*factor for x in real])

    orbit = {encode(n): (i, Q(s, 4*multinomial(n))) for n, (i, s) in lookup.items() if s}
    forward = []
    for key in keys:
        word = key[1] if key else (0,)*11
        counts = [word.count(i) for i in range(6)]
        real, imag = [Q()]*len(reps), [Q()]*len(reps)
        for addr, (a,b) in expand_factors(counts, characters()).items():
            if addr in orbit:
                j, f = orbit[addr]
                real[j] += a*f
                imag[j] += b*f
        assert not any(imag)
        forward.append(real)
    for j, row in enumerate(forward):
        products = [sum(x*y for x,y in zip(row,col) if x and y) for col in zip(*inverse)]
        assert products == [int(i==j) for i in range(len(keys))]
    return keys, inverse, forward


def apply(matrix, vector):
    return [sum(x*y for x,y in zip(row,vector,strict=True) if x and y) for row in matrix]
