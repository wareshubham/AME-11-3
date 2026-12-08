"""Apply one- and two-site centered swap Bessel inequalities exactly."""
from collections import Counter
from fractions import Fraction as Q
import hashlib
import json
from itertools import combinations, permutations, product
from pathlib import Path
import sys


ASSIGNMENT_BLOB = "bffdf9e07b72cbc35c9238a724f37e09a731aaa9"


def exchanged(k, word, sites, a, b):
    from search import group, reduce_word

    perms, index, *_ = group(k)
    changed = list(word)
    for s in sites:
        match = list(perms[word[s]])
        match[a], match[b] = match[b], match[a]
        changed[s] = index[tuple(match)]
    return reduce_word(k, tuple(sorted(changed)))


def sha_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def evaluate(diagram, values):
    key, exponent = diagram
    if not key:
        return Q(1, 3**exponent)
    return values.get(key, Q(0)) / 3**exponent


def ordering(root, prior):
    base, centers = prior.original_keys_and_centers(root / "six-copy-order-bounds/assignment.json.gz")
    keys = prior.extended_keys(base, centers)
    tail = json.loads((root / "three-copy-boundary-swaps/joint.json").read_text())["new_coordinates"]
    keys.extend((k, tuple(w)) for k, w in tail)
    fourier = json.loads((root / "four-copy-shared-boundary/fit.json").read_text())["assignment"]
    keys.extend(sorted({(k, tuple(w)) for (k, w), _ in fourier} - set(keys)))
    assert len(keys) == len(set(keys)) == 64947
    tests = []
    sector_nodes = set()
    for k in (3, 4):
        for key in centers[k]:
            _, word = key
            for a, b in combinations(range(k), 2):
                rest = set(range(2 * k)) - {a, b}
                doubled = prior.reflect(k, word, rest)
                singles = [exchanged(k, word, (i,), a, b) for i in range(11)]
                twisted = [prior.reflect(k, word, rest, (i, a, b)) for i in range(11)]
                for diagram in [doubled, *singles, *twisted]:
                    if diagram[0]:
                        sector_nodes.add(diagram[0])
                tests.append((key, (a, b), doubled, singles))
    keys.extend(sorted(sector_nodes - set(keys)))
    assert len(keys) == len(set(keys)) == 64990
    return keys, tests


def verify_control():
    # Four independent ±1 signs with mean 1/3 reproduce all Gram entries used.
    sets = [()] + [(i,) for i in range(4)] + list(combinations(range(4), 2))
    for i, u in enumerate(sets):
        for v in sets[i:]:
            dot = Q()
            for signs in product((-1, 1), repeat=4):
                mass = Q(2**signs.count(1), 3**4)
                local = tuple(s - Q(1, 3) for s in signs)
                for j in u + v:
                    mass *= local[j]
                dot += mass
            assert dot == ((Q(8, 9)**len(u)) if u == v else 0)


def verify_example(example, observed, values):
    """Rebuild raw matchings and eliminate the uncentered Gram directly."""
    from check_examples import reduce_network, site_edges

    k, word = example["center"]
    a, b = example["ket_pair"]
    perms = list(permutations(range(k)))
    raw = [perms[x] for x in word]
    masks = [0, *(1 << i for i in range(11)),
             *((1 << i) | (1 << j) for i, j in observed)]
    numerators = []
    for mask in masks:
        network = []
        for i, p in enumerate(raw):
            if mask & (1 << i):
                p = tuple(p[b if j == a else a if j == b else j] for j in range(k))
            network.append(p)
        key, e = reduce_network(network)
        key = (key[0], tuple(key[1])) if key else ()
        numerators.append(evaluate((key, e), values))
    key, e = reduce_network([site_edges(p, a, b, False) for p in raw])
    key = (key[0], tuple(key[1])) if key else ()
    diagonal = evaluate((key, e), values)
    matrix = [[Q(1, 3**((x ^ y).bit_count())) for y in masks] + [v]
              for x, v in zip(masks, numerators)]
    matrix.append(numerators + [diagonal])
    for j in range(len(masks)):
        pivot = matrix[j][j]
        assert pivot > 0
        for i in range(j + 1, len(matrix)):
            multiplier = matrix[i][j] / pivot
            for t in range(i, len(matrix)):
                matrix[i][t] -= multiplier * matrix[j][t]
                matrix[t][i] = matrix[i][t]
    assert matrix[-1][-1] == Q(example["slack"])
    return True


def audit(keys, tests, values):
    known = set(keys) | {()}
    counts = {k: Counter(cuts=0, pairs_available=0, pairs_missing=0, failures=0)
              for k in (3, 4)}
    first = {}
    minima = {}
    singleton_minima = {}
    for center, (a, b), doubled, singles in tests:
        k, word = center
        counts[k]["cuts"] += 1
        assert doubled[0] in known and all(h[0] in known for h in singles)
        g = evaluate((center, 0), values)
        hs = [evaluate(h, values) for h in singles]
        single = evaluate(doubled, values) - g*g - Q(9, 8)*sum((h-g/3)**2 for h in hs)
        assert single >= 0
        singleton_minima[k] = min(singleton_minima.get(k, single), single)
        observed = []
        extra = Q(0)
        for i, j in combinations(range(11), 2):
            term = exchanged(k, word, (i, j), a, b)
            if term[0] not in known:
                counts[k]["pairs_missing"] += 1
                continue
            observed.append((i, j))
            counts[k]["pairs_available"] += 1
            residual = evaluate(term, values) - (hs[i]+hs[j])/3 + g/9
            extra += Q(81, 64)*residual**2
        slack = single - extra
        minima[k] = min(minima.get(k, slack), slack)
        if slack < 0:
            counts[k]["failures"] += 1
            if k not in first:
                first[k] = dict(center=center, ket_pair=(a, b), slack=str(slack),
                                singleton_slack=str(single), available_pairs=len(observed))
                first[k]["independent_schur_check"] = verify_example(first[k], observed, values)
    return dict(counts=counts, minimum={k: str(v) for k, v in minima.items()},
                singleton_minimum={k: str(v) for k, v in singleton_minima.items()}, first=first)


def main():
    repo, output = map(Path, sys.argv[1:])
    root = repo.resolve() / "experiments"
    sys.path.insert(0, str(root / "six-copy-swap-resolved"))
    import audit_swap as prior

    path = root / "three-copy-positivity-bridge/collective-assignment.json.gz"
    assert sha_blob(path) == ASSIGNMENT_BLOB
    verify_control()
    keys, tests = ordering(root, prior)
    values = prior.load_assignment(path, keys)
    report = audit(keys, tests, values)
    output.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
