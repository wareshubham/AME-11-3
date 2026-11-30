"""Check which Fourier modes can survive uniform five-site diagonals on two cosets."""

from collections import Counter
from itertools import combinations, product
import json

import numpy as np

from golay_two_cosets import low_weight_words


def physical_labels(sites, max_weight):
    yield (0,) * sites
    for weight in range(1, max_weight + 1):
        for support in combinations(range(sites), weight):
            for values in product((1, 2), repeat=weight):
                label = [0] * sites
                for site, value in zip(support, values, strict=True):
                    label[site] = value
                yield label


def check():
    generator = np.zeros((6, 11), dtype=np.int16)
    for row in range(6):
        generator[row, row:row + 6] = (2, 0, 1, 2, 1, 1)
    labels = np.asarray(list(physical_labels(11, 5)), dtype=np.int16)
    powers = 3 ** np.arange(5, -1, -1)
    characters = (labels @ generator.T % 3) @ powers
    if np.bincount(characters, minlength=729)[0] != 1:
        raise ValueError("A nonzero physical label of weight <=5 represents the identity character")
    histogram = {1: Counter(), 2: Counter()}
    examples = {}
    for representative in list(low_weight_words(tuple(range(11))))[1:]:
        phases = labels @ np.asarray(representative, dtype=np.int16) % 3
        seen = np.zeros((729, 3), dtype=bool)
        seen[characters, phases] = True
        survivors = np.flatnonzero(np.count_nonzero(seen[1:], axis=1) < 2) + 1
        weight = sum(value != 0 for value in representative)
        histogram[weight][len(survivors)] += 1
        if len(survivors) and str(weight) not in examples:
            examples[str(weight)] = {"representative": representative, "surviving_characters": survivors.tolist()}
    return {"physical_labels": len(labels), "characters": 729,
            "surviving_nonzero_character_histogram_by_representative_weight": histogram,
            "example_by_representative_weight": examples}


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
