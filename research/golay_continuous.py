"""Compare two exact ranks of the translated rectangle difference matrix."""
from itertools import combinations, product
import numpy as np
from golay_even_phase import code


def main():
    messages = np.array(list(product(range(3), repeat=6)))
    generator, words = code(messages)
    powers = 3**np.arange(5, -1, -1)
    bits = [1 << i for i in range(len(words))]
    surviving_characters = np.ones(len(words), dtype=bool)
    pivots = {}
    cuts = 0
    for cut in combinations(range(11), 5):
        other = sorted(set(range(11))-set(cut))
        ds = messages[~words[:, other].any(axis=1)]
        if len(ds) == 1:
            continue
        d = ds[1]
        e = messages[~words[:, list(cut)].any(axis=1)][1]
        cuts += 1
        surviving_characters &= ((messages @ d % 3 == 0) | (messages @ e % 3 == 0))
        translations = [((messages + shift) % 3) @ powers for shift in (d, e, d+e)]
        for x, (xd, xe, xde) in enumerate(zip(*translations)):
            # Two disjoint bitsets encode all 729 entries equal to one or two.
            one, two = bits[x] | bits[xde], bits[xd] | bits[xe]
            while one | two:
                col = (one | two).bit_length()-1
                if col not in pivots:
                    pivots[col] = (one, two) if one & bits[col] else (two, one)
                    break
                a, b = pivots[col]
                if one & bits[col]:
                    a, b = b, a
                zero, other_zero = ~(one | two), ~(a | b)
                one, two = ((one & other_zero) | (zero & a) | (two & b),
                            (two & other_zero) | (zero & b) | (one & a))
    print("generator", generator.tolist(), "cuts", cuts, "rational rank",
          int((~surviving_characters).sum()), "mod-three rank", len(pivots))


if __name__ == "__main__":
    main()
