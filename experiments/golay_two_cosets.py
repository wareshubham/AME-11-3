"""Check the colored cut geometry for two full ternary Golay cosets."""

from collections import Counter, defaultdict
from itertools import combinations, product
import json

def add(left, right):
    return tuple((a + b) % 3 for a, b in zip(left, right, strict=True))


def project(word, sites):
    return tuple(word[site] for site in sites)


def low_weight_words(sites):
    yield (0,) * len(sites)
    for weight in (1, 2):
        for support in combinations(sites, weight):
            for values in product((1, 2), repeat=weight):
                entries = dict(zip(support, values, strict=True))
                yield tuple(entries.get(site, 0) for site in sites)


def cut_blocks(code, cut, complement):
    row_columns = defaultdict(set)
    for word in code:
        row_columns[project(word, cut)].add(project(word, complement))
    column_to_rows = defaultdict(set)
    for row, columns in row_columns.items():
        column_to_rows[frozenset(columns)].add(row)
    row_to_group = {}
    distinct_columns = set()
    for index, (columns, rows) in enumerate(column_to_rows.items()):
        if len(rows) != 3 or len(columns) != 3 or distinct_columns.intersection(columns):
            raise ValueError(f"Invalid monochromatic blocks on cut {cut}")
        distinct_columns.update(columns)
        row_to_group.update((row, index) for row in rows)
    if len(column_to_rows) != 81 or len(row_to_group) != 243 or len(distinct_columns) != 243:
        raise ValueError(f"Incomplete block partition on cut {cut}")
    return row_to_group


def check_shift(groups, delta):
    images = defaultdict(set)
    for row, group in groups.items():
        images[group].add(groups[add(row, delta)])
    if any(len(image) != 1 for image in images.values()):
        raise ValueError("Translation does not respect the block partition")
    permutation = {group: next(iter(image)) for group, image in images.items()}
    if any(permutation[group] == group or permutation[permutation[permutation[group]]] != group
           for group in permutation):
        raise ValueError("The group permutation is not a disjoint union of three-cycles")
    return len(set(permutation.values())) // 3


def check():
    # Six shifts of the generator used in the Golay phase certificate.
    generator = (2, 0, 1, 2, 1, 1)
    code = {
        tuple(sum(message[i] * generator[j - i] for i in range(6) if 0 <= j - i < 6) % 3
              for j in range(11))
        for message in product(range(3), repeat=6)
    }
    zero = (0,) * 11
    if len(code) != 729 or min(sum(value != 0 for value in word) for word in code - {zero}) != 5:
        raise ValueError("Expected the ternary [11,6,5] Golay code")
    sites = tuple(range(11))
    cuts = sorted({tuple(i for i, value in enumerate(word) if value) for word in code
                   if sum(value != 0 for value in word) == 5})
    four_set_counts = Counter(subset for cut in cuts for subset in combinations(cut, 4))
    if len(cuts) != 66 or len(four_set_counts) != 330 or set(four_set_counts.values()) != {1}:
        raise ValueError("Unexpected Golay weight-five design")
    reps = list(low_weight_words(sites))[1:]
    if len(reps) + 1 != 3**11 // len(code):
        raise ValueError("Radius-two representatives do not cover all cosets by count")

    checked = set()
    pairs = 0
    for cut in cuts:
        complement = tuple(i for i in sites if i not in cut)
        groups = cut_blocks(code, cut, complement)
        for delta in list(low_weight_words(cut))[1:]:
            if check_shift(groups, delta) != 27:
                raise ValueError("Expected 27 nine-by-nine components")
            delta_by_site = dict(zip(cut, delta, strict=True))
            checked.add(tuple(delta_by_site.get(site, 0) for site in sites))
            pairs += 1
    if checked != set(reps):
        raise ValueError("Some nonzero coset lacks a checked cut")
    return {
        "code_words": len(code), "minimum_distance": 5, "weight_five_cuts": len(cuts),
        "nonzero_cosets": len(checked), "cut_translation_pairs": pairs,
        "nine_by_nine_components_per_pair": 27,
    }


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
