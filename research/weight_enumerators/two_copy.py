"""Exact probabilities per specified set of antisymmetric local outcomes."""
from fractions import Fraction
from math import comb


def probabilities(n, d):
    scale = d ** (n // 2)
    purity = [scale // d ** min(j, n-j) for j in range(n+1)]
    denominator = (1 << n) * scale
    grouped = []
    for k in range(n+1):
        total = sum((-1)**a * comb(k, a) * comb(n-k, b) * purity[a+b]
                    for a in range(k+1) for b in range(n-k+1))
        grouped.append(Fraction(total, denominator))

    # Independent evaluation of each labeled projector by a Walsh transform
    # of the subset purities. Each butterfly inserts one local swap sign.
    direct = [purity[s.bit_count()] for s in range(1 << n)]
    for i in range(n):
        bit = 1 << i
        for s in range(1 << n):
            if not s & bit:
                x, y = direct[s], direct[s | bit]
                direct[s], direct[s | bit] = x+y, x-y
    for s, value in enumerate(direct):
        if Fraction(value, denominator) != grouped[s.bit_count()]:
            raise ArithmeticError("labeled and grouped expansions disagree")
    if sum(comb(n, k)*p for k, p in enumerate(grouped)) != 1:
        raise ArithmeticError("total probability differs from one")
    return grouped


if __name__ == "__main__":
    for k, p in enumerate(probabilities(11, 3)):
        print(k, p)
