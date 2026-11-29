"""Exact Smith-valuation certificate for the ternary Golay phase equations."""

import argparse
from itertools import combinations, product
import json

import numpy as np


def golay_data():
    messages = np.array(list(product(range(3), repeat=6)), dtype=np.int16)
    generator = np.zeros((6, 11), dtype=np.int16)
    for i in range(6):
        generator[i, i : i + 6] = (2, 0, 1, 2, 1, 1)
    words = (messages @ generator) % 3
    assert len(np.unique(words, axis=0)) == 729
    weights = np.count_nonzero(words, axis=1)
    assert min(weights[1:]) == 5

    pairs = []
    base_five = np.array([81, 27, 9, 3, 1])
    for cut in combinations(range(11), 5):
        projection = words[:, cut] @ base_five
        assert np.all(np.bincount(projection, minlength=243) == 3)
        complement = tuple(i for i in range(11) if i not in cut)
        u = np.flatnonzero(np.all(words[:, complement] == 0, axis=1))
        if len(u) == 1:
            continue
        v = np.flatnonzero(projection == 0)
        assert len(u) == len(v) == 3
        pairs.append((u[1], v[1]))

    place_values = 3 ** np.arange(5, -1, -1)
    plus = ((messages[:, None, :] + messages[None, :, :]) % 3) @ place_values
    return messages, pairs, plus


def unit_elimination(matrix, modulus):
    """Mutate a matrix by invertible operations, pivoting on entries prime to 3."""
    rank = 0
    for col in range(matrix.shape[1]):
        candidates = np.flatnonzero(matrix[rank:, col] % 3)
        if not candidates.size:
            continue
        pivot_row = rank + int(candidates[0])
        matrix[[rank, pivot_row], :] = matrix[[pivot_row, rank], :]
        matrix[:, [rank, col]] = matrix[:, [col, rank]]
        pivot = matrix[rank, rank:]
        pivot[:] = pivot * pow(int(pivot[0]), -1, modulus) % modulus
        tail = matrix[rank + 1 :, rank:]
        multiples = tail[:, :1].copy()
        tail[:] = (tail - multiples * pivot) % modulus
        rank += 1
    return rank


def independent_columns(matrix):
    """Return the original columns selected by elimination over GF(3)."""
    echelon = matrix.copy()
    indices = []
    for index in range(echelon.shape[1]):
        column = echelon[:, index]
        pivots = np.flatnonzero(column)
        if not pivots.size:
            continue
        pivot = int(pivots[0])
        indices.append(index)
        # Nonzero residues are their own inverses in GF(3).
        multiples = (echelon[pivot, index + 1 :] * column[pivot]) % 3
        tail = echelon[:, index + 1 :]
        tail[:] = (tail - column[:, None] * multiples) % 3
    return matrix[:, indices]


def check_quadratic_phases(messages, pairs):
    # Columns evaluate D_u D_v of the 21 quadratic monomials x_i x_j.
    evaluations = np.array([
        [messages[u, i] * messages[v, j] + messages[u, j] * messages[v, i]
         for i in range(6) for j in range(i, 6)]
        for u, v in pairs
    ], dtype=np.int16) % 3
    basis = independent_columns(evaluations)
    dimension = basis.shape[1]
    assert unit_elimination(evaluations.copy(), 3) == dimension
    coefficients = np.array(list(product(range(3), repeat=dimension)), dtype=np.int16)
    phase_patterns = (coefficients @ basis.T) % 3
    survivors = np.count_nonzero(np.all(phase_patterns != 0, axis=1))
    return dimension, len(coefficients), int(survivors)


def check(seed, sample_size):
    messages, pairs, plus = golay_data()
    size = len(messages)
    directions = (messages @ messages.T) % 3
    active = np.any(
        np.column_stack([(directions[:, u] != 0) & (directions[:, v] != 0) for u, v in pairs]),
        axis=1,
    )
    rational_rank = int(np.count_nonzero(active))

    rng = np.random.default_rng(seed)
    sample = rng.choice(len(pairs) * size * 2, size=sample_size, replace=False)
    matrix = np.zeros((sample_size, size), dtype=np.int16)
    for row, index in enumerate(sample):
        pair, index = divmod(int(index), size * 2)
        x, swap = divmod(index, 2)
        u, v = pairs[pair]
        if swap:
            u, v = v, u
        xu = plus[x, u]
        xuu = plus[xu, u]
        offsets = [plus[xuu, v], xuu, plus[xu, v], xu, plus[x, v], x]
        assert len(set(offsets)) == 6
        matrix[row, offsets] = (1, 8, 7, 2, 1, 8)

    unit_rank = unit_elimination(matrix, 9)
    residual = matrix[unit_rank:, unit_rank:]
    assert np.all(residual % 3 == 0)
    valuation_one_rank = unit_elimination(residual // 3, 3)

    image_rank, patterns, survivors = check_quadratic_phases(messages, pairs)
    components_bound_certified = unit_rank + valuation_one_rank == rational_rank
    image_covered = components_bound_certified and image_rank == valuation_one_rank
    return {
        "golay_words": size,
        "paired_directions": len(pairs),
        "seed": seed,
        "rows_sampled": sample_size,
        "rational_rank": rational_rank,
        "sample_smith_valuation_zero": unit_rank,
        "sample_smith_valuation_one": valuation_one_rank,
        "quadratic_image_rank": image_rank,
        "quadratic_patterns_checked": patterns,
        "quadratic_patterns_surviving": survivors,
        "quadratic_image_covers_all_complex_phases": image_covered,
        "golay_phase_impossibility_certificate": image_covered and survivors == 0,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=113)
    parser.add_argument("--rows", type=int, default=4096)
    args = parser.parse_args()
    print(json.dumps(check(args.seed, args.rows), indent=2, sort_keys=True))
