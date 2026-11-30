"""Refine the realignment budget using ket and bra copy-swap patterns."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from math import comb, prod
from pathlib import Path

from three_copy_realignment import (
    add, contracted_columns, local_matrices, multinomial, orthogonal_coordinates, scale,
    sector_masses, signed_orbits, word_norms,
)


# Output multiplicity coordinates: trivial SS, trivial AA, adjoint SS,
# adjoint AA, adjoint SA, adjoint AS. The remaining three irreps receive no demand.
LABELS = (
    (0, 1, 1), (0, -1, -1), (1, 1, 1), (1, -1, -1), (1, 1, -1), (1, -1, 1),
)
CONDITIONAL_RANKS = (Fraction(1, 36), Fraction(1, 9), Fraction(8, 36),
                     Fraction(8, 9), Fraction(8, 18), Fraction(8, 18))


def split_coordinates():
    matrices = local_matrices()
    columns = [contracted_columns(matrices, diag) for diag in ((1, 1, 1), (1, -1, 0))]
    dim = 9
    swap = [i % 3 * 3 + i // 3 for i in range(dim)]
    coordinates = [[] for _ in range(6)]
    norms = []
    for label, left, right in LABELS:
        projected = []
        for column in columns[label]:
            entries = []
            for i, j in product(range(dim), repeat=2):
                ordinary = add(column[dim * i + j], scale(column[dim * swap[i] + j], left))
                exchanged = add(column[dim * i + swap[j]],
                                scale(column[dim * swap[i] + swap[j]], left))
                entries.append(scale(add(ordinary, scale(exchanged, right)), Fraction(1, 4)))
            projected.append(entries)
        weights, block_norms = orthogonal_coordinates(projected)
        if len(block_norms) != 1:
            raise ValueError("Unexpected swap-block multiplicity")
        norms.extend(block_norms)
        for row, weight in zip(coordinates, weights, strict=True):
            row.extend(weight)
    return coordinates, norms


def per_swap_word(n):
    """Exact probability of a labeled swap pattern, indexed by its weight."""
    return [sum(Fraction(
        (-1)**i * comb(w, i) * comb(n - w, s - i),
        2**n * 3**min(s, n - s),
    ) for s in range(n + 1) for i in range(max(0, s - (n - w)), min(w, s) + 1))
            for w in range(n + 1)]


def capacities(counts, swap_probabilities):
    tss, taa, ass, aaa, asa, aas = counts
    # The ket and bra swap patterns occur independently in the four-copy vector.
    ss, aa = tss + ass, taa + aaa
    swaps = ss, aa, asa, aas
    paired = swap_probabilities[aa + aas] * swap_probabilities[aa + asa]
    conditional = prod(p**m for p, m in zip(CONDITIONAL_RANKS, counts))
    multiplicity = comb(ss, tss) * comb(aa, taa)
    return swaps, paired, paired * conditional, multiplicity


def refine(source, masses, coarse_alphas, joint_output=False, joint_rows=None):
    n = len(masses) - 1
    swap_probabilities = per_swap_word(n)
    if (sum(comb(n, i) * p for i, p in enumerate(swap_probabilities)) != 1
            or any(p < 0 or p and i % 2 for i, p in enumerate(swap_probabilities))):
        raise ValueError("Invalid swap pattern law")
    coordinates, norms = split_coordinates()
    collapsed = [Fraction(0)] * (n + 1)
    by_swaps = defaultdict(Fraction)
    by_label_count = defaultdict(Fraction)
    swap_cap = {}
    violations = []
    largest_ratio = Fraction(0)
    trivial_checks = 0
    words = word_norms(source, n, coordinates, norms)
    for counts, norm in sorted(words.items()):
        s = sum(counts[2:])
        collapsed[s] += multinomial(counts[:2]) * multinomial(counts[2:]) * norm
        if not masses[s]:
            raise ValueError("A refined block in a vanishing input sector is nonzero")
        requirement = 8**(2 * s) * norm / masses[s]
        swaps, cap, simple_budget, multiplicity = capacities(counts, swap_probabilities)
        by_swaps[swaps] += requirement * multiplicity
        by_label_count[swaps, n - s, s] += requirement * multiplicity
        swap_cap[swaps] = cap
        if not s:
            ss, aa, _, _ = swaps
            if cap / (6**ss * 3**aa) != requirement:
                raise ValueError("The all-trivial block differs from its fixed swap budget")
            trivial_checks += 1
        if requirement > simple_budget:
            violations.append({"counts": counts, "required": str(requirement), "budget": str(simple_budget)})
        if simple_budget:
            largest_ratio = max(largest_ratio, requirement / simple_budget)
    if collapsed != coarse_alphas:
        raise ValueError("The swap-refined transform disagrees with the coarse calculation")
    necessary_violations = [
        {"swap_counts": counts, "required": str(value), "budget": str(swap_cap[counts])}
        for counts, value in sorted(by_swaps.items()) if value > swap_cap[counts]
    ]
    report = {
        "explicit_law_status": "exact_feasible" if not violations else "rejected",
        "necessary_swap_caps_status": "satisfied" if not necessary_violations else "exact_violation",
        "explicit_law_violations": violations,
        "necessary_swap_caps_violations": necessary_violations,
        "largest_ratio_on_positive_explicit_budgets": str(largest_ratio),
        "nonzero_refined_patterns": len(words),
        "nonzero_swap_patterns": len(by_swaps),
        "all_trivial_block_checks": trivial_checks,
        "coarse_sector_checks": len(collapsed),
        "per_swap_word_probabilities": list(map(str, swap_probabilities)),
    }
    if joint_output:
        from three_copy_swap_budget import joint_budget

        report["joint_budget"] = joint_budget(n, swap_probabilities, by_label_count, joint_rows)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("coarse_report", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--joint-budget", action="store_true")
    args = parser.parse_args()
    saved = json.loads(args.witness.read_text())
    alphas = list(map(Fraction, json.loads(args.coarse_report.read_text())["alphas"]))
    reps, lookup = signed_orbits()
    weights = list(map(Fraction, saved["weights"]))
    n = sum(reps[0])
    if len(weights) != len(reps) or len(alphas) != n + 1:
        raise ValueError("Incorrect input artifact dimensions")
    source = {counts: sign * weights[i] for counts, (i, sign) in lookup.items() if sign}
    previous = json.loads(args.output.read_text()) if args.verify else None
    joint_rows = previous["joint_budget"]["probabilities"] if args.verify and args.joint_budget else None
    report = refine(source, sector_masses(n), alphas, args.joint_budget, joint_rows)
    report = json.loads(json.dumps(report))
    if args.verify:
        if report != previous:
            raise ValueError("The saved swap report disagrees with exact recomputation")
    else:
        args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    summary = {
        key: len(value) if key.endswith("_violations") else value
        for key, value in report.items() if key not in ("per_swap_word_probabilities", "joint_budget")
    }
    if args.joint_budget:
        summary["joint_budget"] = {k: v for k, v in report["joint_budget"].items() if k != "probabilities"}
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
