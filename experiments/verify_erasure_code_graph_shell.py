"""Independently replay the finite graph neighborhood by batched column elimination."""

import argparse
from itertools import combinations, islice, product
import json
from pathlib import Path

import numpy as np

from gate_repair import DAHBI, rank_mod3


def cut_tables():
    cuts = list(combinations(range(11), 5))
    remainder = [tuple(i for i in range(11) if i not in cut) for cut in cuts]
    membership = np.zeros((len(cuts), 11), dtype=np.int32)
    for i, cut in enumerate(cuts):
        membership[i, list(cut)] = 1
    return np.array(cuts), np.array(remainder), membership


def rank_matrices(matrices):
    """Eliminate columns in the transpose of each crossing adjacency."""
    count = len(matrices)
    remaining = np.ones((count, 6), dtype=bool)
    ids = np.arange(count)
    for index in range(5):
        usable = remaining & (matrices[:, :, index] != 0)
        proceed = usable.any(axis=1)
        selected = usable.argmax(axis=1)
        pivot = matrices[ids, selected, index:].copy()
        leading = pivot[:, 0].copy()
        remaining[ids[proceed], selected[proceed]] = False
        factor = (matrices[:, :, index] * leading[:, None]) % 3
        factor *= remaining & proceed[:, None]
        matrices[:, :, index:] = (matrices[:, :, index:] - factor[:, :, None] * pivot[:, None, :]) % 3
    return 6 - remaining.sum(axis=1)


def graphs(seed, count):
    for edges in combinations(list(combinations(range(11), 2)), count):
        for shifts in product((1, 2), repeat=count):
            graph = seed.copy()
            for (i, j), shift in zip(edges, shifts, strict=True):
                graph[i, j] = graph[j, i] = (graph[i, j] + shift) % 3
            yield graph


def verify(seed, report):
    cuts, remainder, membership = cut_tables()
    if tuple(map(tuple, seed.tolist())) != DAHBI:
        raise ValueError("Seed differs from the archived Dahbi adjacency")
    shell_sizes, exact, minimum_failures = [], [], []
    best = None
    for radius in range(3):
        stream = graphs(seed, radius)
        total, code_refs, minimum = 0, 0, 211
        while batch := list(islice(stream, 24)):
            adjacencies = np.stack(batch)
            matrices = adjacencies[:, cuts[:, None, :], remainder[:, :, None]]
            rank = rank_matrices(matrices.reshape(-1, 6, 5)).reshape(len(batch), len(cuts))
            defects = np.power(3, 5 - rank) - 1
            failed = (defects != 0).astype(np.int32) @ membership
            losses = defects @ membership
            code_refs += int((failed == 0).sum())
            minimum = min(minimum, int(failed.min()))
            total += len(batch)
            scores = zip(failed.flat, losses.flat,
                         ((defects != 0).sum(axis=1)[:, None] - failed).flat,
                         (defects.sum(axis=1)[:, None] - losses).flat, strict=True)
            value = tuple(map(int, min(scores)))
            best = value if best is None else min(best, value)
        shell_sizes.append(total)
        exact.append(code_refs)
        minimum_failures.append(minimum)
    recorded = np.array(report["adjacency"], dtype=np.int16)
    if not np.array_equal(recorded, recorded.T) or np.any(recorded.diagonal()) or not np.isin(recorded, (0, 1, 2)).all():
        raise ValueError("The recorded optimum is not a valid graph")
    if np.count_nonzero(np.triu(recorded != seed, 1)) > 2:
        raise ValueError("The recorded optimum is outside the neighborhood")
    reference = report["reference_zero_based"]
    losses = [3 ** (5 - rank_mod3(recorded[np.ix_(cut, other)])) - 1
              for cut, other in zip(cuts, remainder, strict=True)]
    two_groups = [[loss for cut, loss in zip(cuts, losses, strict=True) if (reference in cut) == group]
                  for group in (True, False)]
    check = tuple(value for group in two_groups for value in (sum(x > 0 for x in group), sum(group)))
    if (report["shell_sizes"] != shell_sizes or report["exact_code_reference_counts"] != exact
            or report["best_erasure_failure_by_shell"] != minimum_failures
            or tuple(report["score"]) != best or check != best):
        raise ValueError("Exhaustive graph replay disagrees")
    return {"verified": True, "graphs_checked": sum(shell_sizes), "reference_choices_checked": 11 * sum(shell_sizes),
            "cuts_per_graph": len(cuts), "minimum_failed_erasures": min(minimum_failures), "exact_code_references": sum(exact)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(np.loadtxt(args.seed, dtype=np.int16), json.loads(args.report.read_text())), indent=2))
