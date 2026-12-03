"""Exhaust every graph-encoder reference coupling for selected physical graphs."""

import argparse
from itertools import combinations, product
import json
from pathlib import Path

import numpy as np

from gate_repair import DAHBI, rank_mod3


def project_words(words, coordinates):
    powers = 3 ** np.arange(len(coordinates) - 1, -1, -1)
    return words[:, coordinates].astype(np.int32) @ powers


def enumerate_couplings(physical_graph, cuts, patterns, lookup):
    counts = np.zeros(3**10, dtype=np.int16)
    impossible = 0
    for erased, kept, projected in zip(*cuts, lookup, strict=True):
        crossing = physical_graph[np.ix_(erased, kept)]
        span = (patterns @ crossing) % 3
        words = project_words(span, list(range(6)))
        if np.unique(words).size < 81:
            impossible += 1
            counts += 1
        else:
            blocked = np.zeros(729, dtype=bool)
            blocked[words] = True
            counts += blocked[projected]
    return counts, impossible


def controls():
    encoded = np.array(list(product(range(3), repeat=2)))
    basis = np.array([[1, 0, 1], [0, 1, 1]])
    span = (encoded @ basis) % 3
    projected = set(project_words(span, [0, 1, 2]))
    for row in product(range(3), repeat=3):
        blocked = project_words(np.array([row]), [0, 1, 2])[0] in projected
        if blocked != (rank_mod3([*basis, row]) == 2):
            raise ValueError("Row-span membership does not match exact rank")


def search():
    seed = np.array(DAHBI, dtype=np.int16)
    candidates = np.array(list(product(range(3), repeat=10)), dtype=np.int16)
    patterns = np.array(list(product(range(3), repeat=4)), dtype=np.int16)
    erased = list(combinations(range(10), 4))
    kept = [tuple(i for i in range(10) if i not in cut) for cut in erased]
    lookup = [project_words(candidates, list(indices)).astype(np.int16) for indices in kept]
    trials = []
    best = None
    for reference in range(11):
        physical = [i for i in range(11) if i != reference]
        graph = seed[np.ix_(physical, physical)]
        counts, impossible = enumerate_couplings(graph, (erased, kept), patterns, lookup)
        minimum = int(counts.min())
        minimizing = np.flatnonzero(counts == minimum)
        original = seed[reference, physical][None, :]
        original_index = int(project_words(original, list(range(10)))[0])
        chosen = original_index if counts[original_index] == minimum else int(minimizing[0])
        logical = candidates[chosen]
        independent = sum(rank_mod3([*graph[np.ix_(sites, remaining)], logical[list(remaining)]]) != 5
                          for sites, remaining in zip(erased, kept, strict=True))
        if independent != minimum:
            raise ValueError("Direct GF(3) replay differs for the chosen coupling")
        record = {"reference_zero_based": reference, "couplings_checked": len(candidates),
                  "exact_code_couplings": int((counts == 0).sum()), "unavoidable_failed_erasures": impossible,
                  "original_failed_erasures": int(counts[original_index]), "minimum_failed_erasures": minimum,
                  "minimizer_count": len(minimizing), "logical_coupling": logical.tolist()}
        trials.append(record)
        if best is None or minimum < best["minimum_failed_erasures"]:
            adjacent = seed.copy()
            adjacent[reference, physical] = adjacent[physical, reference] = logical
            best = {**record, "adjacency": adjacent.tolist()}
    return {"cut_count_per_coupling": len(erased), "couplings_checked": sum(x["couplings_checked"] for x in trials),
            "exact_code_couplings": sum(x["exact_code_couplings"] for x in trials), "references": trials, "best": best}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    controls()
    if args.output:
        args.output.write_text(json.dumps(search(), indent=2) + "\n")
    else:
        print("Exact GF(3) row-span membership control passed.")
