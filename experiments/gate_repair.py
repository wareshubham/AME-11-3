"""Exact cut ranks and Pauli transfer support tests for one gate on a qutrit graph state."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path

import numpy as np


# Dahbi, arXiv:2605.05167v3, equations 56–58. Site labels in the report are one-based.
DAHBI = (
    (0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 0),
    (1, 0, 1, 0, 2, 2, 1, 0, 0, 0, 0),
    (0, 1, 0, 1, 2, 1, 0, 0, 0, 1, 0),
    (2, 0, 1, 0, 2, 2, 0, 2, 0, 2, 2),
    (1, 2, 2, 2, 0, 2, 2, 0, 0, 0, 1),
    (0, 2, 1, 2, 2, 0, 2, 2, 2, 1, 0),
    (2, 1, 0, 0, 2, 2, 0, 0, 2, 0, 1),
    (1, 0, 0, 2, 0, 2, 0, 0, 2, 2, 2),
    (0, 0, 0, 0, 0, 2, 2, 2, 0, 1, 1),
    (0, 0, 1, 2, 0, 1, 0, 2, 1, 0, 0),
    (0, 0, 0, 2, 1, 0, 1, 2, 1, 0, 0),
)
DAHBI_BAD_CUTS = (
    (1, 2, 3, 4, 5), (1, 2, 3, 6, 10), (1, 2, 4, 8, 9),
    (1, 2, 5, 7, 11), (1, 2, 6, 7, 8), (1, 2, 9, 10, 11),
)
DAHBI_ENUMERATOR = (1, 0, 0, 0, 0, 12, 888, 3960, 14970, 42500, 66240, 48576)

# Fourier transform the third and fourth sites of sum_ab |a,b,a+b,a+2b>.
AME4 = ((0, 0, 1, 1), (0, 0, 1, 2), (1, 1, 0, 0), (1, 2, 0, 0))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def one_based(sites):
    return tuple(site + 1 for site in sites)


def rank_mod3(rows):
    rows = [list(row) for row in rows]
    rank = 0
    for column in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        leading = rows[rank][column]
        for i in range(rank + 1, len(rows)):
            multiplier = leading * rows[i][column]
            rows[i] = [(a - multiplier * b) % 3 for a, b in zip(rows[i], rows[rank])]
        rank += 1
        if rank == len(rows):
            break
    return rank


def graph_labels(adjacency):
    n = len(adjacency)
    x = np.array(list(product(range(3), repeat=n)), dtype=np.int16)
    z = x @ np.asarray(adjacency, dtype=np.int16) % 3
    return 3 * x + z


def cut_profile(adjacency, labels, max_cut):
    n = len(adjacency)
    # Encode each stabilizer support as a binary mask and count its subsets.
    masks = (labels != 0) @ (1 << np.arange(n))
    supported = np.bincount(masks, minlength=1 << n)
    for i in range(n):
        half = 1 << i
        blocks = supported.reshape(-1, 2 * half)
        blocks[:, half:] += blocks[:, :half]

    profile = {}
    bad_cuts = []
    for size in range(1, max_cut + 1):
        counts = Counter()
        for cut in combinations(range(n), size):
            complement = sorted(set(range(n)).difference(cut))
            rank = rank_mod3([[adjacency[i][j] for j in complement] for i in cut])
            deficit = size - rank
            mask = sum(1 << i for i in cut)
            require(supported[mask] == 3**deficit, f"Cut-rank and stabilizer counts differ on {cut}")
            counts[deficit] += 1
            if size == max_cut and deficit:
                bad_cuts.append(cut)
        profile[str(size)] = dict(sorted(counts.items()))
    return profile, bad_cuts


def splits_all(support, bad_cuts):
    return all(0 < len(support.intersection(cut)) < len(support) for cut in bad_cuts)


def transfer_mask(labels, weights, support, max_cut):
    outside = sorted(set(range(labels.shape[1])).difference(support))
    complement = labels[:, outside]
    outside_ids = complement @ (9 ** np.arange(len(outside) - 1, -1, -1))
    require(len(np.unique(outside_ids)) == len(labels), f"Outside labels collide for {support}")

    local = labels[:, support]
    local_ids = local @ (9 ** np.arange(len(support) - 1, -1, -1))
    outside_weights = weights - np.count_nonzero(local, axis=1)
    minima = np.full(9**len(support), max_cut + 1, dtype=np.int16)
    np.minimum.at(minima, local_ids[1:], outside_weights[1:])

    # Label zero is fixed by conjugation. A local identity term can only expose
    # a low-weight stabilizer that is entirely outside the proposed gate.
    require(minima[0] > max_cut, f"A low-weight stabilizer misses gate {support}")
    row_weights = np.count_nonzero(np.array(list(product(range(9), repeat=len(support)))), axis=1)[1:]
    thresholds = np.maximum(1, max_cut + 1 - minima[1:])
    failed_identity_labels = np.flatnonzero(row_weights < thresholds) + 1
    low_weight_labels = weights[1:] <= max_cut
    require(np.array_equal(failed_identity_labels, np.unique(local_ids[1:][low_weight_labels])),
            f"Identity-gate failures differ from the seed's low-weight stabilizers for {support}")

    # Each column permits precisely the rows of weight at least its threshold.
    # These neighborhoods are nested, so only their threshold counts matter for Hall.
    hall = [
        {
            "threshold": threshold,
            "required_columns": int(np.count_nonzero(thresholds >= threshold)),
            "available_rows": int(np.count_nonzero(row_weights >= threshold)),
        }
        for threshold in sorted(set(thresholds) | set(range(1, len(support) + 1)))
    ]
    for entry in hall:
        entry["threshold"] = int(entry["threshold"])
    failed_hall = [entry for entry in hall if entry["required_columns"] > entry["available_rows"]]

    # Independent constructive check: match the strictest columns first.
    row_order = np.argsort(-row_weights, kind="stable")
    column_order = np.argsort(-thresholds, kind="stable")
    sorted_match = np.all(row_weights[row_order] >= thresholds[column_order])
    require(sorted_match == (not failed_hall), f"Matching and Hall disagree for {support}")
    return {
        "sites": one_based(support),
        "outside_weight_clip": max_cut + 1,
        "minimum_outside_weights_clipped": minima.tolist(),
        "failed_identity_entries": len(failed_identity_labels),
        "failed_identity_expectations": int(np.count_nonzero(low_weight_labels)),
        "hall": hall,
        "failed_hall": failed_hall,
    }


def pilot():
    labels = graph_labels(DAHBI)
    weights = np.count_nonzero(labels, axis=1)
    require(tuple(np.bincount(weights)) == DAHBI_ENUMERATOR, "Seed weight enumerator differs")
    profile, bad_cuts = cut_profile(DAHBI, labels, 5)
    require(tuple(map(one_based, bad_cuts)) == DAHBI_BAD_CUTS, "Seed bad cuts differ")
    require(all(set(profile[str(size)]) == {0} for size in range(1, 5)), "Seed lacks 4-uniformity")

    control_labels = graph_labels(AME4)
    control_profile, control_bad_cuts = cut_profile(AME4, control_labels, 2)
    require(not control_bad_cuts, "AME(4,3) control failed")
    control_mask = transfer_mask(control_labels, np.count_nonzero(control_labels, axis=1), (0, 1), 2)
    require(not control_mask["failed_hall"] and not control_mask["failed_identity_entries"],
            "AME(4,3) control mask must allow the identity")

    supports = {
        size: [support for support in combinations(range(11), size) if splits_all(set(support), bad_cuts)]
        for size in (1, 2, 3)
    }
    require(tuple(map(len, supports.values())) == (0, 0, 42), "Unexpected eligible support counts")
    masks = [transfer_mask(labels, weights, support, 5) for support in supports[3]]
    cut_defects = [3**deficit - 1 for deficit, count in profile["5"].items() for _ in range(count)]
    return {
        "seed": "Dahbi arXiv:2605.05167v3, equations 56–58",
        "site_labels": "one-based",
        "label_order": "base nine, site digits 3x+z, first gate site most significant",
        "weight_enumerator": DAHBI_ENUMERATOR,
        "profile_by_cut_size": profile,
        "bad_five_cuts": tuple(map(one_based, bad_cuts)),
        "max_defect": max(cut_defects),
        "mean_defect": str(Fraction(sum(cut_defects), len(cut_defects))),
        "ame4_control": {"profile_by_cut_size": control_profile, "mask": control_mask},
        "eligible_support_counts": {size: len(choices) for size, choices in supports.items()},
        "hall_survivors": sum(not mask["failed_hall"] for mask in masks),
        "masks": masks,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = pilot()
    args.output.write_text(json.dumps(result, ensure_ascii=False, separators=(",", ":")) + "\n")
    print(json.dumps({key: value for key, value in result.items() if key not in ("masks", "ame4_control")}))


if __name__ == "__main__":
    main()
