"""Check the Golay character reduction and phase constraints on nonsplitting cuts."""

import argparse
from itertools import combinations, product
import json
from pathlib import Path

import numpy as np

from golay_phase_rank import golay_data, independent_columns, unit_elimination
from golay_short_shifts import CHARACTERS, DIMENSION, GENERATOR, SITES, ambient_labels, character


CHARACTER_VECTORS = np.array(list(product(range(3), repeat=DIMENSION)), dtype=np.int16)
POWERS = 3 ** np.arange(DIMENSION - 1, -1, -1)
MONOMIALS = tuple(combinations(range(DIMENSION), 2)) + tuple((i, i) for i in range(DIMENSION))


def character_reduction(labels, i, j):
    mask = (1 << i) | (1 << j)
    trace_support = {index for physical, _, index in labels if not physical & mask}
    if len(trace_support) != CHARACTERS:
        raise ValueError(f"Trace coverage failed on pair {(i, j)}")
    short = sorted({index for physical, _, index in labels if not physical & mask and physical.bit_count() <= 3})
    t = CHARACTER_VECTORS[character([int(k == i) for k in range(SITES)])]
    second = CHARACTER_VECTORS[character([int(k == j) for k in range(SITES)])]
    for coefficient in (1, 2):
        s = (second - coefficient * t) % 3
        covered = {int(x) for k in range(3) for x in ((CHARACTER_VECTORS[short] + k * s) % 3) @ POWERS}
        missing = {int(((a * t + k * s) % 3) @ POWERS) for a in (1, 2) for k in range(3)}
        if len(missing) != 6 or missing != set(range(CHARACTERS)) - covered:
            raise ValueError(f"Unexpected missing characters on pair {(i, j)} with slope {coefficient}")
    return len(trace_support)


def quadratic_screen(messages, pairs):
    evaluations = np.array([
        [messages[u, i] * messages[v, j] + messages[u, j] * messages[v, i] for i, j in MONOMIALS]
        for u, v in pairs
    ], dtype=np.int16) % 3
    basis = independent_columns(evaluations)
    rank = basis.shape[1]
    coefficients = np.array(list(product(range(3), repeat=rank)), dtype=np.int16)
    patterns = coefficients @ basis.T % 3
    passing = np.flatnonzero(np.all(patterns != 0, axis=1))
    example = None
    if len(passing):
        coordinates = np.zeros(len(MONOMIALS), dtype=np.int16)
        for k, column in enumerate(basis.T):
            position = np.flatnonzero(np.all(evaluations.T == column, axis=1))[0]
            coordinates[position] = coefficients[passing[0], k]
        if not np.all(evaluations @ coordinates % 3 == patterns[passing[0]]):
            raise ValueError("The recovered quadratic witness failed exact substitution")
        example = [[i, j, int(value)] for (i, j), value in zip(MONOMIALS, coordinates) if value]
    return rank, len(coefficients), len(passing), example


def smith_bound(directions, pairs, plus, seed, rows):
    word_count = plus.shape[0]
    rational_rank = int(np.count_nonzero(np.any(np.column_stack([
        (directions[:, u] != 0) & (directions[:, v] != 0) for u, v in pairs
    ]), axis=1)))
    rng = np.random.default_rng(seed)
    sample = rng.choice(len(pairs) * word_count * 2, size=rows, replace=False)
    matrix = np.zeros((rows, word_count), dtype=np.int16)
    for row, index in enumerate(sample):
        pair, index = divmod(int(index), word_count * 2)
        x, swap = divmod(index, 2)
        u, v = pairs[pair]
        if swap:
            u, v = v, u
        xu = plus[x, u]
        xuu = plus[xu, u]
        matrix[row, [plus[xuu, v], xuu, plus[xu, v], xu, plus[x, v], x]] = (1, 8, 7, 2, 1, 8)
    unit_rank = unit_elimination(matrix, 9)
    residual = matrix[unit_rank:, unit_rank:]
    if np.any(residual % 3):
        raise ValueError("Smith unit elimination left a non-divisible residue")
    valuation_one = unit_elimination(residual // 3, 3)
    return rational_rank, unit_rank, valuation_one


def check(output, seed, rows):
    messages, cuts, plus = golay_data()
    generator = np.zeros((DIMENSION, SITES), dtype=np.int16)
    for i in range(DIMENSION):
        generator[i, i:i + len(GENERATOR)] = GENERATOR
    words = messages @ generator % 3
    directions = messages @ messages.T % 3
    labels = ambient_labels()
    report = {"seed": seed, "sample_rows": rows, "pairs": []}
    for i, j in combinations(range(SITES), 2):
        trace_modes = character_reduction(labels, i, j)
        retained = [(u, v) for u, v in cuts if bool(words[u, i]) == bool(words[u, j])]
        if len(retained) != 30:
            raise ValueError("Unexpected number of non-splitting interacting cuts")
        rank, checked, survivors, example = quadratic_screen(messages, retained)
        info = {"sites": [i + 1, j + 1], "trace_character_count": trace_modes,
                "missing_traceless_characters_per_slope": 6, "interacting_cuts": len(retained),
                "quadratic_image_rank": rank, "quadratic_patterns_checked": checked,
                "quadratic_survivors": survivors, "quadratic_witness": example}
        if not survivors:
            rational, unit, one = smith_bound(directions, retained, plus, seed, rows)
            info.update(rational_rank=rational, sample_smith_valuation_zero=unit,
                        sample_smith_valuation_one=one,
                        nonsplitting_cuts_exclude_all_phases=(unit + one == rational and one == rank))
        else:
            info["nonsplitting_cuts_exclude_all_phases"] = False
        report["pairs"].append(info)
        output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return {"pairs": len(report["pairs"]), "pairs_with_quadratic_survivors":
            sum(bool(x["quadratic_survivors"]) for x in report["pairs"]),
            "pairs_excluded_for_all_phases": sum(x["nonsplitting_cuts_exclude_all_phases"] for x in report["pairs"]),
            "quadratic_survivor_counts": sorted({x["quadratic_survivors"] for x in report["pairs"]})}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--seed", type=int, default=113)
    parser.add_argument("--rows", type=int, default=4096)
    args = parser.parse_args()
    print(json.dumps(check(args.output, args.seed, args.rows), sort_keys=True))


if __name__ == "__main__":
    main()
