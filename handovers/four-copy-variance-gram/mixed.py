"""Six extra mixed Haar identities in the full count-law Gram search."""
from fractions import Fraction
from functools import cache
from hashlib import sha256
from pathlib import Path
from itertools import combinations, permutations
from math import comb
import os
import sys

import pooled
import unpooled
from search import TARGET, augmented, control, gram, retain_dual
from four_copy_pair_moments import model, sectors

SECTORS = sectors()
EXCHANGE = list(permutations(range(4))).index((2, 3, 0, 1))
FACTORS = [6 * int(i == 0) - traces[EXCHANGE] // 4
           for i, (_, _, _, traces) in enumerate(SECTORS)]


@cache
def signed_counts(outside):
    terms = {(0, 0, 0): 1}
    for sign, multiplicity in enumerate(outside):
        h1 = 1 if sign < 2 else -1
        h2 = 1 if sign % 2 == 0 else -1
        for _ in range(multiplicity):
            updated = terms.copy()
            for (a, b, t), value in terms.items():
                for x, y, z, factor in ((1, 0, 0, h1), (0, 1, 0, h2), (0, 0, 1, h1*h2)):
                    key = (a+x, b+y, t+z)
                    if max(key[0], key[1]) + key[2] <= 5:
                        updated[key] = updated.get(key, 0) + value*factor
            terms = updated
    return [terms.get((5-t, 5-t, t), 0) for t in range(6)]


def mixed_model():
    counts, rhs, columns, groups, partition = augmented()
    def extended(selected):
        for i, col in zip(selected, columns(selected), strict=True):
            n, signs = counts[i]
            row = [0]*6
            for a, factor in enumerate(FACTORS):
                if n[a] and factor:
                    outside = list(signs)
                    outside[SECTORS[a][1]] -= 1
                    for t, value in enumerate(signed_counts(tuple(outside))):
                        row[t] += n[a]*factor*value
            yield col + [(len(rhs)+t, v) for t, v in enumerate(row) if v]
    return counts, rhs + [TARGET*comb(5,t)**2 for t in range(6)], extended, groups, partition


@cache
def antisymmetric_rows():
    counts, _, _ = model()
    diagonal = [traces[EXCHANGE] // 4 if sign == 3 else 0
                for _, sign, _, traces in SECTORS]
    plus, minus = diagonal.index(1), diagonal.index(-1)
    assert diagonal.count(1) == diagonal.count(-1) == 1
    rows = []
    for k in range(6, 11):
        p2 = sum(Fraction((-1)**j * comb(k,j), 3**min(j,11-j))
                 for j in range(k+1)) / 2**k
        row = {}
        for i, (n, _) in enumerate(counts):
            coefficient = sum((-1)**j * comb(n[minus], j) * comb(n[plus], k-j)
                              for j in range(k+1))
            if coefficient:
                row[i] = coefficient
        rows.append((row, comb(11,k) * p2**2 / 3**k))
    return rows


def checks():
    control()
    weights = gram.read_weights(Path("certificates/four_copy_full_gram_sdp.json.gz"))
    assert unpooled.ranks(weights) == [16,8,4,2,1]
    assert pooled.replay(weights) == [12,6,2,1,0]
    row, bound = antisymmetric_rows()[2]
    value = sum(weights.get(i, 0)*c for i,c in row.items()) / comb(11,8)
    assert value > bound / comb(11,8) > 0
    assert sha256(str(value).encode()).hexdigest() == "d4d867f38d357ecf8b0bec766deb8d6956f2fcbeb3613af08842928a6298b4ee"
    print("Eight-site signed purity verified:", float(value))
    assert FACTORS == [5,1,0,0,-1,-1,0,0,1]
    cuts = [sum(1 << i for i in c) for c in combinations(range(10),5)]
    for counts in ((10,0,0,0), (2,3,4,1), (0,0,0,10)):
        signs = [s for s,k in enumerate(counts) for _ in range(k)]
        first, second = [sum(1 << i for i,s in enumerate(signs) if s & bit) for bit in (2,1)]
        result = [0]*6
        for j in cuts:
            for k in cuts:
                result[(j & k).bit_count()] += (-1)**((j & first).bit_count()+(k & second).bit_count())
        assert result == signed_counts(counts)
    print("Six mixed coefficients passed ordered-cut controls.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--control"]:
        checks()
    else:
        if os.environ.get("AME_VARIANCE_DUAL"):
            retain_dual(os.environ["AME_VARIANCE_DUAL"])
        original_inequalities = gram.marginal_inequalities
        def strengthened(overlaps):
            return original_inequalities(overlaps) + antisymmetric_rows()
        gram.marginal_inequalities = strengthened
        pooled.install(gram)
        pooled.install(gram, unpooled.entries, unpooled.ranks, "exact_word_ranks")
        gram.conditioned_model = mixed_model
        gram.main()
