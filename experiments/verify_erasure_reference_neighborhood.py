"""Independently replay the graph coupling screen by parity-check equations."""

import argparse
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

import numpy as np

from gate_repair import DAHBI


def checks_for(crossing):
    reduced = crossing.copy()
    pivots = []
    for col in range(reduced.shape[1]):
        row = len(pivots)
        eligible = np.flatnonzero(reduced[row:, col])
        if not len(eligible):
            continue
        pivot = row + eligible[0]
        reduced[[row, pivot]] = reduced[[pivot, row]]
        reduced[row] = reduced[row] * reduced[row, col] % 3
        for other in range(reduced.shape[0]):
            if other != row and reduced[other, col]:
                reduced[other] = (reduced[other] - reduced[other, col] * reduced[row]) % 3
        pivots.append(col)
        if len(pivots) == reduced.shape[0]:
            break
    if len(pivots) < reduced.shape[0]:
        return None
    free = [i for i in range(reduced.shape[1]) if i not in pivots]
    checks = np.eye(reduced.shape[1], dtype=np.int16)[:, free]
    checks[pivots, :] = (-reduced[:, free]) % 3
    if np.any((crossing @ checks) % 3):
        raise ValueError("Computed parity check does not annihilate the crossing rows")
    return checks


def verify(radius, report):
    graph = np.array(DAHBI, dtype=np.int16)
    physical_edges = list(combinations(range(10), 2))
    cuts = [(list(e), [i for i in range(10) if i not in e]) for e in combinations(range(10), 4)]
    six_words = np.array(list(product(range(3), repeat=6)), dtype=np.int16)
    ten_words = np.array(list(product(range(3), repeat=10)), dtype=np.int16)
    powers = np.array([243, 81, 27, 9, 3, 1], dtype=np.int16)
    projected = [ten_words[:, kept] @ powers for _, kept in cuts]
    @lru_cache(maxsize=16384)
    def separating_slices(data):
        matrix = np.frombuffer(data, dtype=np.int16).reshape(4, 6)
        parity = checks_for(matrix)
        return None if parity is None else np.any((six_words @ parity) % 3, axis=1)

    count = 0
    survivors = 0
    graphs_with_code = 0
    for reference in range(11):
        physical = [i for i in range(11) if i != reference]
        base = graph[np.ix_(physical, physical)]
        for changed in combinations(physical_edges, radius):
            for increments in product((1, 2), repeat=radius):
                adjacency = base.copy()
                for (i, j), delta in zip(changed, increments, strict=True):
                    adjacency[i, j] = adjacency[j, i] = (base[i, j] + delta) % 3
                alive = np.arange(len(ten_words))
                for (erased, kept), table in zip(cuts, projected, strict=True):
                    separates = separating_slices(adjacency[np.ix_(erased, kept)].tobytes())
                    if separates is None:
                        alive = alive[:0]
                        break
                    alive = alive[separates[table[alive]]]
                    if not len(alive):
                        break
                count += 1
                graphs_with_code += bool(len(alive))
                survivors += len(alive)
    expected_graphs = report["physical_graphs_checked"] if radius else len(report["references"])
    expected_graphs_with_code = (report["physical_graphs_with_code"] if radius else
                                 sum(row["exact_code_couplings"] > 0 for row in report["references"]))
    if (expected_graphs != count or report["couplings_checked"] != count * len(ten_words)
            or expected_graphs_with_code != graphs_with_code or report["exact_code_couplings"] != survivors):
        raise ValueError("Parity-check replay of the coupling screen disagrees")
    return {"verified": True, "physical_graphs_checked": count, "couplings_checked": count * len(ten_words),
            "physical_graphs_with_code": graphs_with_code, "exact_code_couplings": survivors}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("radius", type=int, choices=(0, 1, 2))
    parser.add_argument("result", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.radius, json.loads(args.result.read_text())), indent=2))
