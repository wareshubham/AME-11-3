"""Exact finite-dimensional witnesses for tracial projector moments."""

from fractions import Fraction
from itertools import combinations, product
import json

from projector_shadows import marginal_overlap


def word_trace(word, counts, pair_blocks):
    """Trace a product in a direct sum of diagonal and two-dimensional blocks."""
    support = frozenset(word)
    value = Fraction(sum(count for mask, count in counts.items() if support <= mask))
    for pair in combinations(range(7), 2):
        if not support:
            value += 2 * pair_blocks
        elif support <= frozenset(pair):
            switches = sum(left != right for left, right in zip(word, word[1:] + word[:1]))
            value += pair_blocks * Fraction(1, 4) ** (switches // 2)
    return value


def witness(triple_count, pair_blocks, residual_rank, pair_overlap, dimension):
    # Four two-dimensional blocks per pair replace one unit of overlap.
    pair_count = pair_overlap - 5 * triple_count - pair_blocks // 4
    single_count = residual_rank - 6 * (pair_count + pair_blocks) - 15 * triple_count
    counts = {
        frozenset(sites): count
        for size, count in enumerate((single_count, pair_count, triple_count), 1)
        for sites in combinations(range(7), size)
    }
    counts[frozenset()] = dimension - sum(counts.values()) - 42 * pair_blocks
    if min(counts.values()) < 0:
        raise ArithmeticError("Block multiplicities must be nonnegative")

    def trace(word):
        return word_trace(word, counts, pair_blocks)

    words = [()] + [(i,) for i in range(7)] + [
        (i, j) for i, j in product(range(7), repeat=2) if i != j
    ]
    gram = [[trace(left[::-1] + right) for right in words] for left in words]
    if (
        gram[0][0] != dimension
        or any(trace((i,)) != residual_rank for i in range(7))
        or any(trace(pair) != pair_overlap for pair in combinations(range(7), 2))
        or any(trace(triple) != triple_count for triple in combinations(range(7), 3))
        or any(gram[i][j] != gram[j][i] for i, j in product(range(len(words)), repeat=2))
        or any(gram[i][i] < 0 for i in range(len(words)))
    ):
        raise ArithmeticError("Trace or Gram consistency check failed")

    return {
        "diagonal_multiplicity_per_subset_size": [
            counts[frozenset(range(size))] for size in range(4)
        ],
        "two_dimensional_blocks_per_pair": pair_blocks,
        "distinct_triple_residual_trace": triple_count,
        "alternating_pair_residual_trace": str(trace((0, 1, 0, 1))),
        "gram_size": len(words),
    }


def run():
    total_dimension = 3**7
    common_rank = 3**4
    lifted_rank = 3 * 3**5
    sites = (1 << 7) - 1

    def purity(mask):
        size = mask.bit_count()
        return Fraction(1, 3**min(size, 11 - size))

    overlap = (3**5)**2 * marginal_overlap(sites, 3, sites ^ 1, sites ^ 2, sites, purity)
    if overlap != 243:
        raise ArithmeticError("Unexpected pair overlap")
    residual_rank = lifted_rank - common_rank
    residual_overlap = int(overlap) - common_rank
    dimension = total_dimension - common_rank
    witnesses = [
        witness(triples, blocks, residual_rank, residual_overlap, dimension)
        for triples, blocks in ((22, 0), (24, 4), (27, 0))
    ]
    return {
        "ambient_dimension": total_dimension,
        "common_projector_rank": common_rank,
        "residual_dimension": dimension,
        "residual_projector_rank": residual_rank,
        "distinct_residual_pair_overlap": residual_overlap,
        "witnesses": witnesses,
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
