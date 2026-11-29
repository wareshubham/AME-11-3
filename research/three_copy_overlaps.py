"""Certify feasibility by constructing an actual state for each grouped relaxation."""
from itertools import combinations, permutations, product
from random import Random
import json


def rank(rows):
    basis = {}
    for row in rows:
        row = row[:]
        for col in range(len(row)):
            if row[col] == 0:
                continue
            if col not in basis:
                basis[col] = [(v * row[col]) % 3 for v in row]
                break
            scale = row[col]
            row = [(v - scale*w) % 3 for v, w in zip(row, basis[col])]
    return len(basis)


def union_cuts(sizes):
    for selected in product((False, True), repeat=len(sizes)):
        mask = [flag for flag, size in zip(selected, sizes) for _ in range(size)]
        left = [i for i, flag in enumerate(mask) if flag]
        right = [i for i, flag in enumerate(mask) if not flag]
        if 0 < len(left) <= len(right):
            yield left, right


def ghz_control():
    # Every supported input has the same triple of copy labels at each site.
    words = list(permutations(range(3)))
    swaps = [p for p in words if sum(i == j for i, j in enumerate(p)) == 1]
    masks = list(product((False, True), repeat=3))
    for a, b in permutations(swaps, 2):
        for s, t in product(masks, repeat=2):
            hits = 0
            for labels in product(range(3), repeat=3):
                sites = []
                for x, y in zip(s, t):
                    sites.append(tuple(labels[(a if x else words[0])[
                        (b if y else words[0])[i]]] for i in range(3)))
                hits += sites[0] == sites[1] == sites[2]
            exponent = sum(0 < sum(mask) < 3 for mask in (s, t))
            if hits * 3**exponent != 27:
                raise ArithmeticError("GHZ contraction disagrees with flat marginal identity")


def main():
    ghz_control()
    rng = Random(3311)
    for overlap in range(1, 6):
        cuts = list(union_cuts([x for x in (6-overlap, 6-overlap, overlap, overlap-1) if x]))
        for trial in range(1, 1001):
            graph = [[0]*11 for _ in range(11)]
            for i, j in combinations(range(11), 2):
                graph[i][j] = graph[j][i] = rng.randrange(3)
            if all(rank([[graph[i][j] for j in right] for i in left]) == len(left)
                   for left, right in cuts):
                print(json.dumps(dict(overlap=overlap, trial=trial, cuts=len(cuts),
                                      upper=["".join(map(str,row[i+1:])) for i,row in enumerate(graph)])))
                break
        else:
            raise RuntimeError(f"search exhausted for overlap {overlap}")


if __name__ == "__main__":
    main()
