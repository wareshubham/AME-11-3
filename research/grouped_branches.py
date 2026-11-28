"""Construct and verify exact weight-grouped transition Gram moments."""
from fractions import Fraction
from itertools import product
import json
from math import comb


def main():
    # Invert the eleven-site pure marginal purities per exact support.
    sector = []
    for w in range(12):
        sector.append(3**max(0, 2*w-11) - sum(comb(w,k)*sector[k] for k in range(w)))
    pairs = [(Fraction(sector[w])-Fraction(sector[w+1],8), Fraction(3*sector[w+1],8))
             for w in range(11)]

    def gram(w, i, j, k, l):
        a, b = pairs[w]
        return a*(i == j and k == l) + b*(i == k and j == l)

    def reduced(s, i, j, k, l):
        return sum(comb(s,w)*gram(w,i,j,k,l) for w in range(s+1)) / 3**s

    for w, (a, b) in enumerate(pairs):
        assert min(b, 3*a+b) >= 0  # scalar and traceless matrix sectors
        assert int(b > 0)*8 + int(3*a+b > 0) <= 8**w
    for i,j,k,l in product(range(3), repeat=4):
        assert gram(0,i,j,k,l) == int(i == j and k == l)
        assert all(gram(w,i,j,k,l) == 0 for w in range(1,5))
        for s in range(11):
            assert reduced(s,i,j,k,l) == reduced(10-s,l,j,k,i)
    assert sum(gram(5,i,i,j,j) for i,j in product(range(3),repeat=2)) == 0
    print(json.dumps({"per_exact_support_ab":[[str(a),str(b)] for a,b in pairs]}))


if __name__ == "__main__":
    main()
