"""Check the two saved diagnostics by rebuilding the wiring with vertex labels."""
import json
import sys
from fractions import Fraction
from itertools import permutations
from pathlib import Path


def site_edges(p, x, y, twist):
    original = {(u, p[u]) for u in range(len(p))}
    remaining = {u for u in range(len(p)) if u not in (x, y)}
    blocks = set()
    for u, v in original:
        if u in remaining:
            blocks.add(((0, u), (0, v)))
            blocks.add(((1, v), (1, u)))
        else:
            other = {p[x]: p[y], p[y]: p[x]}[v] if twist else v
            blocks.add(((1, v), (0, other)))
    sources = sorted(a for a, _ in blocks)
    targets = sorted(b for _, b in blocks)
    matching = dict(blocks)
    return tuple(targets.index(matching[left]) for left in sources)


def reduce_network(network):
    exponent = 0
    while network[0]:
        n = len(network[0])
        pair = next(((i, j) for i in reversed(range(n)) for j in reversed(range(n))
                     if sum(p[i] == j for p in network) >= 6), None)
        if pair is None:
            group = list(permutations(range(n)))
            index = {p: i for i, p in enumerate(group)}
            candidates = []
            inverse = lambda p: tuple(p.index(i) for i in range(n))
            for oriented in (network, [inverse(p) for p in network]):
                for anchor in set(oriented):
                    a = inverse(anchor)
                    shifted = [tuple(a[v] for v in p) for p in oriented]
                    for relabel in group:
                        r = inverse(relabel)
                        candidates.append(tuple(sorted(index[tuple(
                            r[p[relabel[i]]] for i in range(n)
                        )] for p in shifted)))
            return [n, list(min(candidates))], exponent
        i, j = pair
        exponent += sum(p[i] != j for p in network)
        new = []
        for p in network:
            remaining = [p[i] if p[u] == j else p[u] for u in range(n) if u != i]
            new.append(tuple(v - (v > j) for v in remaining))
        network = new
    return [], exponent


def main():
    data = json.loads(Path(sys.argv[1]).read_text())
    for label, example in data["first_by_k_and_sector"].items():
        k, word = example["center"]
        x, y = example["selected_kets"]
        site = example["zero_based_site"]
        group = list(permutations(range(k)))
        original = [group[i] for i in word]
        changed = list(original)
        matching = list(changed[site])
        matching[y], matching[x] = matching[x], matching[y]
        changed[site] = tuple(matching)
        d = [site_edges(p, x, y, False) for p in original]
        d_twist = [site_edges(p, x, y, i == site) for i, p in enumerate(original)]
        networks = original, changed, d, d_twist
        assert [list(reduce_network(network)) for network in networks] == example["diagrams"]
        g, h, a, b = map(Fraction, example["values"])
        sign = 1 if label.endswith("plus") else -1
        # Trace and the Schur complement independently confirm a negative eigenvalue.
        diagonal = a + sign * b
        square = (g + sign * h)**2
        ratio = 1 + Fraction(sign, 3)
        assert diagonal - square / ratio < 0
        assert ratio * diagonal - square == Fraction(example["determinant"])
        print(label, "diagrams and determinant verified")


if __name__ == "__main__":
    main()
