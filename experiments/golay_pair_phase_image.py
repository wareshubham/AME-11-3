"""Exhaust the finite mixed-difference image on the nonsplitting Golay cuts."""

import argparse
from itertools import combinations
import json
from pathlib import Path

import numpy as np

from golay_pair_screen import DIMENSION, GENERATOR, SITES, smith_bound
from golay_phase_rank import golay_data, independent_columns


def message_words(messages):
    generator = np.zeros((DIMENSION, SITES), dtype=np.int16)
    for row in range(DIMENSION):
        generator[row, row:row + len(GENERATOR)] = GENERATOR
    return messages @ generator % 3


def pair_transitivity(words):
    permutations = [tuple((i + 1) % SITES for i in range(SITES)), tuple(3 * i % SITES for i in range(SITES))]
    code = {tuple(word) for word in words}
    if any({tuple(word[list(perm)]) for word in words} != code for perm in permutations):
        raise ValueError("A proposed site permutation does not preserve the Golay code")
    orbit = {(0, 1)}
    pending = [(0, 1)]
    while pending:
        i, j = pending.pop()
        for perm in permutations:
            target = tuple(sorted((perm[i], perm[j])))
            if target not in orbit:
                orbit.add(target)
                pending.append(target)
    if orbit != set(combinations(range(SITES), 2)):
        raise ValueError("The checked symmetries do not cover all unordered pairs")
    return len(orbit)


def sample_mod_three(pairs, plus, seed, rows):
    word_count = plus.shape[0]
    rng = np.random.default_rng(seed)
    ids = rng.choice(len(pairs) * word_count * 2, size=rows, replace=False)
    matrix = np.zeros((rows, word_count), dtype=np.int16)
    for row, index in enumerate(ids):
        pair, offset = divmod(int(index), word_count * 2)
        x, swap = divmod(offset, 2)
        u, v = pairs[pair]
        if swap:
            u, v = v, u
        xu = plus[x, u]
        xuu = plus[xu, u]
        matrix[row, [plus[xuu, v], xuu, plus[xu, v], xu, plus[x, v], x]] = (1, 2, 1, 2, 1, 2)
    return matrix


def nullspace(matrix):
    echelon = matrix.copy()
    pivots = []
    for column in range(echelon.shape[1]):
        rank = len(pivots)
        subcolumn = echelon[rank:, column]
        nonzero = np.flatnonzero(subcolumn)
        if not len(nonzero):
            continue
        pivot = rank + int(nonzero[0])
        echelon[[rank, pivot], :] = echelon[[pivot, rank], :]
        echelon[rank] = echelon[rank] * echelon[rank, column] % 3
        below = rank + 1 + np.flatnonzero(echelon[rank + 1:, column])
        echelon[below, column:] = (echelon[below, column:]
                                  - echelon[below, column, None] * echelon[rank, column:]) % 3
        pivots.append(column)
    free = sorted(set(range(echelon.shape[1])) - set(pivots))
    basis = np.zeros((echelon.shape[1], len(free)), dtype=np.int16)
    basis[free, np.arange(len(free))] = 1
    for row, column in reversed(list(enumerate(pivots))):
        basis[column] = -(echelon[row, column + 1:] @ basis[column + 1:]) % 3
    if np.any(matrix @ basis % 3):
        raise ValueError("Computed nullspace basis does not lie in the sampled kernel")
    return len(pivots), basis


def full_mixed_differences(basis, pairs, plus):
    mixed = []
    full_kernel = True
    for u, v in pairs:
        xu, xv = plus[:, u], plus[:, v]
        form = (basis[plus[xu, v]] - basis[xu] - basis[xv] + basis) % 3
        mixed.append(form)
        if np.any(form[xu] != form) or np.any(form[xv] != form):
            full_kernel = False
    return np.concatenate(mixed), full_kernel


def search(forms, smith_exponent_count):
    image_basis = independent_columns(forms)
    rank = image_basis.shape[1]
    if rank > smith_exponent_count:
        raise ValueError("The full mod-three image exceeds the Smith bound")
    nonzero = np.any(image_basis, axis=1)
    if not np.all(nonzero):
        return {"image_rank": rank, "checked_assignments": 0, "survivors": 0, "identically_zero_form": True}
    first_entries = image_basis[np.arange(len(image_basis)), np.argmax(image_basis != 0, axis=1)]
    tests = np.unique(image_basis * first_entries[:, None] % 3, axis=0)
    count = 3 ** rank
    powers = 3 ** np.arange(rank - 1, -1, -1)
    candidates = (np.arange(count)[:, None] // powers % 3).astype(np.int16)
    applied = 0
    for test in tests:
        candidates = candidates[candidates @ test % 3 != 0]
        applied += 1
        if not len(candidates):
            break
    return {"image_rank": rank, "checked_assignments": count, "survivors": len(candidates),
            "constraints_up_to_sign": len(tests), "constraints_applied": applied}


def check(archived):
    report = json.loads(archived.read_text())
    seed, rows = report["seed"], report["sample_rows"]
    assert report["pairs"][0]["sites"] == [1, 2]
    messages, cuts, plus = golay_data()
    words = message_words(messages)
    orbit = pair_transitivity(words)
    retained = [(u, v) for u, v in cuts if bool(words[u, 0]) == bool(words[u, 1])]
    rational, unit, one = smith_bound(messages @ messages.T % 3, retained, plus, seed, rows)
    if unit + one != rational:
        raise ValueError("The sampled Smith calculation did not bound the exponent by three")
    rank, basis = nullspace(sample_mod_three(retained, plus, seed, rows))
    if rank != unit:
        raise ValueError("The independent mod-three kernel disagrees with the Smith unit count")
    forms, full_kernel = full_mixed_differences(basis, retained, plus)
    if not full_kernel:
        raise ValueError("The sampled mod-three basis does not satisfy all homogeneous equations")
    result = search(forms, one)
    return {"pair_orbit_size": orbit, "representative_pair": [1, 2], "retained_cuts": len(retained),
            "rational_rank": rational, "sample_mod_three_rank": rank, "sample_valuation_one": one,
            "sample_kernel_satisfies_all_homogeneous_rows": full_kernel,
            "nonsplitting_cuts_exclude_all_phases": result["survivors"] == 0, **result}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archived", type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    args = parser.parse_args()
    report = check(args.archived)
    if args.verify is not None:
        if json.loads(args.verify.read_text()) != report:
            raise ValueError("The archived phase-image report disagrees with exact verification")
    else:
        args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
