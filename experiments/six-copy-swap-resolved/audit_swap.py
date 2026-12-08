"""Audit both local swap sectors of the archived six-copy split witness."""
import gzip
import hashlib
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, islice
from pathlib import Path

from search import backgrounds, group, reduce_word, relation

SPLIT_DIGEST = "a0392d8b3cf9ea2b1697ff1ff21274614bb98bc97fbaf5560002e0e3144efb6e"


def reflect(k, word, side, twist=None):
    """Double the chosen vertices, with an optional twist on two exposed wires."""
    ket = {v: i for i, v in enumerate(v for v in range(k) if v in side)}
    bra = {
        v: len(ket) + i
        for i, v in enumerate(v for v in range(k) if v + k in side)
    }
    permutations = group(k)[0]
    index = group(len(side))[1]
    reflected = []
    for site, position in enumerate(word):
        p = permutations[position]
        matching = [None] * len(side)
        for x, y in enumerate(p):
            if x in ket:
                matching[ket[x]] = bra.get(y, ket[x])
            if y in bra:
                matching[bra[y]] = ket.get(x, bra[y])
        if twist is not None and site == twist[0]:
            _, x, y = twist
            i, j = bra[p[x]], bra[p[y]]
            matching[i], matching[j] = matching[j], matching[i]
        reflected.append(index[tuple(matching)])
    return reduce_word(len(side), tuple(sorted(reflected)))


def pairs_at_cut(k, size):
    vertices = set(range(2 * k))
    for others in combinations(range(1, 2 * k), size - 1):
        left = {0, *others}
        yield left, vertices - left


def load_assignment(path, keys):
    with gzip.open(path, "rt") as file:
        rows = json.load(file)
    return {keys[i]: Fraction(value) for i, value in rows}


def original_keys_and_centers(old_path):
    keys = set()
    for bg, base in islice(backgrounds(113006), 30000):
        keys.update(relation(bg, base))
    keys = sorted(keys - {()})
    assert len(keys) == 64293
    old = load_assignment(old_path, keys)
    centers = {k: [key for key in keys if key[0] == k and old.get(key)][:20]
               for k in range(3, 7)}
    assert all(len(group) == 20 for group in centers.values())
    return keys, centers


def extended_keys(keys, centers):
    diagonal = set()
    for k, group_centers in centers.items():
        for _, word in group_centers:
            for size in range(max(1, 2 * k - 6), min(6, 2 * k - 1) + 1):
                for left, right in pairs_at_cut(k, size):
                    for side in (left, right):
                        diagonal.add(reflect(k, word, side)[0])
    additional = sorted(diagonal - set(keys) - {()})
    assert len(additional) == 275, len(additional)
    return keys + additional


def exchanged(k, word, site, x, y):
    permutations, index, *_ = group(k)
    matching = list(permutations[word[site]])
    matching[x], matching[y] = matching[y], matching[x]
    changed = (*word[:site], index[tuple(matching)], *word[site + 1:])
    return reduce_word(k, tuple(sorted(changed)))


def audit(centers, values, available):
    def evaluate(diagram):
        key, exponent = diagram
        if not key:
            return Fraction(1, 3**exponent)
        if key in available:
            return values.get(key, Fraction(0)) / 3**exponent
        return None

    counts = {k: Counter() for k in (3, 4)}
    first = {}
    for k in counts:
        for center in centers[k]:
            _, word = center
            for x, y in combinations(range(k), 2):
                side = set(range(2 * k)) - {x, y}
                ordinary = reflect(k, word, side)
                for site in range(11):
                    diagrams = ((center, 0), exchanged(k, word, site, x, y),
                                ordinary, reflect(k, word, side, (site, x, y)))
                    evaluated = tuple(map(evaluate, diagrams))
                    counts[k]["candidates"] += 1
                    g, twist_g, d, twist_d = evaluated
                    for label, value in zip(("g", "twist_g", "d", "twist_d"), evaluated):
                        if value is None:
                            counts[k]["unknown_" + label] += 1
                    if None in evaluated:
                        continue
                    counts[k]["complete"] += 1
                    for name, sign in (("plus", 1), ("minus", -1)):
                        diagonal = d + sign * twist_d
                        determinant = (1 + Fraction(sign, 3)) * diagonal - (g + sign * twist_g)**2
                        if diagonal < 0:
                            counts[k][name + "_negative_diagonal"] += 1
                        if determinant < 0:
                            counts[k][name + "_negative_determinant"] += 1
                            first.setdefault(f"{k}_{name}", {
                                "center": center, "selected_kets": (x, y),
                                "zero_based_site": site, "diagrams": diagrams,
                                "values": list(map(str, evaluated)),
                                "determinant": str(determinant),
                            })
    return {"counts": counts, "first_by_k_and_sector": first}


def main():
    import sys

    old, split, output = map(Path, sys.argv[1:])
    assert hashlib.sha256(split.read_bytes()).hexdigest() == SPLIT_DIGEST
    assert reduce_word(2, (0,) * 11) == ((), 0)
    assert reduce_word(2, (0,) * 10 + (1,)) == ((), 1)
    keys, centers = original_keys_and_centers(old)
    keys = extended_keys(keys, centers)
    values = load_assignment(split, keys)
    result = audit(centers, values, set(keys))
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
