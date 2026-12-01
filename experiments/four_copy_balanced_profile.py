"""Exact coefficient formulas coupling balanced copy words to profile effects."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

from four_copy_paired_swaps import multinomial
from four_copy_projection_overlap import GROUP, IRREP_LABELS, LOCAL_MATRICES, NORMS


GROUP_INDEX = {p: i for i, p in enumerate(GROUP)}
PRODUCT = tuple(tuple(GROUP_INDEX[tuple(g[j] for j in h)] for h in GROUP) for g in GROUP)
INVERSE = tuple(row.index(0) for row in PRODUCT)
DIAGONAL_NUMERATORS = tuple(
    tuple(matrix[j*(len(labels)+1)] for matrix in LOCAL_MATRICES[rep])
    for rep, labels in enumerate(IRREP_LABELS) for j in range(len(labels))
)
CHARACTERS = tuple(
    tuple(sum(Q(DIAGONAL_NUMERATORS[i][g], NORMS[i]) for i in labels) for g in range(24))
    for labels in IRREP_LABELS
)
if any(value.denominator != 1 for row in CHARACTERS for value in row):
    raise ValueError("Nonintegral character")
CHARACTERS = tuple(tuple(map(int, row)) for row in CHARACTERS)


def oriented_words(word):
    forward = tuple(sorted(Counter(word).items()))
    backward = tuple(sorted(Counter(INVERSE[label] for label in word).items()))
    return (forward,) if forward == backward else (forward, backward)


@lru_cache(maxsize=8192)
def assignment_coefficient(multiplicities, targets, increments, kernels):
    coefficients = {(0,) * len(targets): 1}
    for size, kernel in zip(multiplicities, kernels, strict=True):
        terms = [(positions, value) for positions,value in zip(increments, kernel, strict=True) if value]
        for _ in range(size):
            following = defaultdict(int)
            for counts, old in coefficients.items():
                for positions, value in terms:
                    if all(counts[j] < targets[j] for j in positions):
                        updated = list(counts)
                        for j in positions:
                            updated[j] += 1
                        following[tuple(updated)] += old * value
            coefficients = following
    return coefficients.get(targets, 0)


def profile_observable_trace(profile, word):
    """Trace of a Hermitian averaged copy word compressed to the invariant space."""
    if sum(profile) != len(word):
        raise ValueError("Profile and word have different site counts")
    variants = oriented_words(word)
    value = Q(0)
    for variant in variants:
        labels, targets = zip(*variant)
        increments = tuple((j,) for j in range(len(labels)))
        numerator = sum(assignment_coefficient(
            tuple(profile), targets, increments,
            tuple(tuple(row[PRODUCT[g][b]] for b in labels) for row in CHARACTERS)
        ) for g in range(24))
        value += Q(numerator, 24 * multinomial(targets))
    return value / len(variants)


def count_observable_overlap(count, word):
    """Trace of a detailed count effect times a compressed Hermitian word."""
    if sum(count) != len(word):
        raise ValueError("Count and word have different site counts")
    variants = oriented_words(word)
    multiplicity = prod(multinomial(tuple(count[j] for j in labels)) for labels in IRREP_LABELS)
    norms = prod(norm**size for norm,size in zip(NORMS, count, strict=True))
    value = Q(0)
    for variant in variants:
        labels, targets = zip(*variant)
        increments = tuple((j,) for j in range(len(labels)))
        numerator = 0
        for g in range(24):
            for h in range(24):
                composed = tuple(PRODUCT[PRODUCT[g][b]][h] for b in labels)
                kernels = tuple(tuple(row[b] for b in composed) for row in DIAGONAL_NUMERATORS)
                numerator += assignment_coefficient(tuple(count), targets, increments, kernels)
        value += Q(multiplicity * numerator, 24**2 * multinomial(targets) * norms)
    return value / len(variants)


def profile_observable_overlap(profile, word, other):
    """Trace of the product of two compressed Hermitian averaged words."""
    if sum(profile) != len(word) or len(word) != len(other):
        raise ValueError("Profile and words have different site counts")
    variants, partners = oriented_words(word), oriented_words(other)
    value = Q(0)
    for variant in variants:
        labels, targets = zip(*variant)
        for partner in partners:
            labels_other, targets_other = zip(*partner)
            increments = tuple((j, k+len(labels)) for j in range(len(labels)) for k in range(len(labels_other)))
            numerator = 0
            for g in range(24):
                for h in range(24):
                    composed = tuple(PRODUCT[PRODUCT[PRODUCT[g][a]][h]][b]
                                     for a in labels for b in labels_other)
                    kernels = tuple(tuple(row[p] for p in composed) for row in CHARACTERS)
                    numerator += assignment_coefficient(tuple(profile), targets+targets_other, increments, kernels)
            value += Q(numerator, 24**2 * multinomial(targets) * multinomial(targets_other))
    return value / (len(variants) * len(partners))
