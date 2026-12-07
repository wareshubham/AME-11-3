"""Exact arithmetic replay of the 27-copy extension and 4617-copy scalar test.

Only the Python standard library is needed. Site permutations are averaged by
enumerating all subsets. No code or fitted weights are imported from the search.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, prod


WEIGHTS = tuple(map(Fraction, (
    "3592624640113489981/15006476146160369664",
    "1862049153155009/78158729927918592",
    "780452674523815397/5002158715386789888",
    "1362448396690560725/3751619036540092416",
    "62254975243585/361845971888512",
    "1029833569947/22615373243032",
)))


@lru_cache(None)
def werner(block, cut, sign):
    # Trace of a partial swap and of its product with the full block swap.
    j = cut.bit_count()
    numerator = 3 ** (2 * block - j) + sign * 3 ** (block + j)
    return Fraction(numerator, 3 ** (2 * block) + sign * 3 ** block)


def split(mask, sizes):
    for block in sizes:
        yield block, mask % (1 << block)
        mask >>= block


def product_werner(mask, sizes, signs):
    return prod(werner(block, cut, sign) for (block, cut), sign
                in zip(split(mask, sizes), signs, strict=True))


@lru_cache(None)
def code_purity(block, cut, ame_four):
    if ame_four:
        assert block == 4
        words = [(x, y, (x + y) % 3, (x + 2*y) % 3)
                 for x, y in product(range(3), repeat=2)]
    else:
        words = [(x,) * block for x in range(3)]
    # Direct partial trace of the pure uniform superposition on these words.
    reduced = Counter()
    for a, b in product(words, repeat=2):
        if all(a[i] == b[i] for i in range(block) if not (cut >> i & 1)):
            pair = tuple((a[i], b[i]) for i in range(block) if cut >> i & 1)
            reduced[pair] += 1
    return Fraction(sum(value**2 for value in reduced.values()), len(words)**2)


def product_code(mask, sizes, ame_four):
    return prod(code_purity(block, cut, flag) for (block, cut), flag
                in zip(split(mask, sizes), ame_four, strict=True))


def rectangular(mask, sizes, width):
    height = 3 ** sizes[0]
    copies = width * height
    # Central transposition sum acts by the sum of the contents.
    contents = sum(col - row for row in range(height) for col in range(width))
    c = Fraction(contents, comb(copies, 2))
    even = product_werner(mask, sizes, (1, 1))
    odd = product_werner(mask, sizes, (-1, -1))
    return ((1 + c) * even + (1 - c) * odd) / 2


def verify_extension():
    assert all(weight > 0 for weight in WEIGHTS) and sum(WEIGHTS) == 1
    totals = [Fraction(0) for _ in range(12)]
    for mask in range(1 << 11):
        values = (
            product_werner(mask, (6, 5), (-1, -1)),
            product_werner(mask, (3, 3, 1, 1, 1, 1, 1), (-1, -1, 1, 1, 1, 1, 1)),
            product_werner(mask, (3, 3, 1, 4), (-1, -1, 1, 1)),
            rectangular(mask, (2, 9), 3),
            product_code(mask, (4, 4, 3), (True, True, False)),
            product_code(mask, (2, 2, 7), (False, False, False)),
        )
        totals[mask.bit_count()] += sum(w*v for w, v in zip(WEIGHTS, values, strict=True))
    for j, total in enumerate(totals):
        assert total / comb(11, j) == Fraction(1, 3**min(j, 11-j))
    print("27 copies, 2048 subsets, all twelve size averages match exactly.")


def verify_scalar():
    cuts = [m for m in range(1 << 11) if m.bit_count() == 5]
    even, odd = (sum(product_werner(m, (5, 6), (sign, sign)) for m in cuts)
                 / len(cuts) for sign in (1, -1))
    assert (even, odd) == (Fraction(162499, 5143215), Fraction(-4091, 195657))
    for width in range(1, 21):
        copies = 243 * width
        c = Fraction(width - 243, copies - 1)
        gap = ((1 + c)*even + (1 - c)*odd)/2 - Fraction(1, 243)
        assert gap == Fraction(2*(7758423*width - 152513773), 47806605*(copies-1))
        assert (gap < 0) == (width <= 19)
        if width == 19:
            print(f"{copies} copies, scalar trial gap per cut = {gap}.")


if __name__ == "__main__":
    verify_extension()
    verify_scalar()
