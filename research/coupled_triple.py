"""Test one triple with all eight membership patterns against one graph state."""
import json
from itertools import combinations, product
from random import Random

from three_copy_overlaps import rank, union_cuts


def main():
    cuts = sorted(union_cuts([1, 1, 1, 2, 1, 2, 2, 1]),
                  key=lambda cut: -len(cut[0]))
    rng = Random(3312)
    for trial in range(1, 15001):
        graph = [[0]*11 for _ in range(11)]
        for i, j in combinations(range(11), 2):
            graph[i][j] = graph[j][i] = rng.randrange(3)
        if not all(rank([[graph[i][j] for j in b] for i in a]) == len(a)
                   for a, b in cuts):
            continue
        # Independently test injectivity by enumerating all ternary row combinations.
        for a, b in cuts:
            images = {tuple(sum(v*graph[i][j] for v, i in zip(vec, a)) % 3 for j in b)
                      for vec in product(range(3), repeat=len(a))}
            if len(images) != 3**len(a):
                raise ArithmeticError("kernel check failed")
        all_five = combinations(range(11), 5)
        defects = [a for a in all_five if rank([[graph[i][j] for j in range(11)
                    if j not in a] for i in a]) < 5]
        print(json.dumps(dict(trial=trial, cuts=len(cuts), five_site_failures=len(defects),
                              first_failed_cut=defects[0] if defects else None, graph=graph)))
        return
    print("Search budget exhausted")


if __name__ == "__main__":
    main()
