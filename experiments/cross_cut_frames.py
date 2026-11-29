"""Verify sparse conditional Weyl frame equations on exact graph controls."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
import json
from pathlib import Path


# Dahbi, arXiv:2605.05167v3, Appendix 8, Equation 56.
DAHBI_GRAPH = (
    "01021021000",
    "10102210000",
    "01012100010",
    "20102202022",
    "12220220001",
    "02122022210",
    "21002200201",
    "10020200222",
    "00000222011",
    "00120102100",
    "00021012100",
)
DAHBI_BAD_CUTS = (
    (1, 2, 3, 4, 5),
    (1, 2, 3, 6, 10),
    (1, 2, 4, 8, 9),
    (1, 2, 5, 7, 11),
    (1, 2, 6, 7, 8),
    (1, 2, 9, 10, 11),
)
OMEGA = ((1, 0), (0, 1), (-1, -1))
DIAGONAL_FIELDS = (
    "nonzero_coefficients",
    "convolution_mismatches",
    "nonidentity_squared_norm",
    "low_weight_compression_failures",
    "full_weight_trace_failures",
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def wheel_graph():
    return tuple(
        tuple(int(i != j and (0 in (i, j) or (i - j) % 5 in (1, 4))) for j in range(6))
        for i in range(6)
    )


def rank_mod3(matrix):
    rows = [list(row) for row in matrix]
    pivot = 0
    for column in range(len(rows[0])):
        index = next((i for i in range(pivot, len(rows)) if rows[i][column]), None)
        if index is None:
            continue
        rows[pivot], rows[index] = rows[index], rows[pivot]
        diagonal = rows[pivot][column]
        for i in range(pivot + 1, len(rows)):
            scale = rows[i][column] * diagonal
            rows[i] = [(a - scale * b) % 3 for a, b in zip(rows[i], rows[pivot])]
        pivot += 1
    return pivot


def bad_cuts(graph):
    require(
        all(len(row) == len(graph) and row[i] == 0 for i, row in enumerate(graph))
        and all(graph[i][j] == graph[j][i] for i, j in combinations(range(len(graph)), 2)),
        "Expected a symmetric zero-diagonal graph",
    )
    sites = range(len(graph))
    return [
        tuple(i + 1 for i in cut)
        for cut in combinations(sites, len(graph) // 2)
        if rank_mod3([[graph[i][j] for j in sites if j not in cut] for i in cut]) != len(cut)
    ]


def short_stabilizer_supports(graph):
    counts = Counter()
    for size in range(1, len(graph) // 2 + 1):
        for sites in combinations(range(len(graph)), size):
            for values in product((1, 2), repeat=size):
                support = tuple(
                    i + 1 for i, row in enumerate(graph)
                    if i in sites or sum(row[j] * a for j, a in zip(sites, values)) % 3
                )
                if len(support) <= len(graph) // 2:
                    counts[support] += 1
    return counts


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def add_label(a, b):
    return tuple(tuple((x + y) % 3 for x, y in zip(v, w)) for v, w in zip(a, b))


def support(label):
    return {i for i, (x, z) in enumerate(zip(*label)) if x or z}


def add_product(accumulator, key, left, right, phase):
    # A matrix entry in the graph controls is zero or a power of omega.
    for i, j, a in left:
        for k, l, b in right:
            if j == k:
                p, q = OMEGA[(a + b + phase) % 3]
                x, y = accumulator[key].get((i, l), (0, 0))
                accumulator[key][i, l] = x + p, y + q


class ConditionalGraph:
    def __init__(self, graph, reference):
        self.sites = tuple(i for i in range(1, len(graph) + 1) if i != reference)
        self.adjacency = tuple(tuple(graph[i - 1][j - 1] for j in self.sites) for i in self.sites)
        self.flag = tuple(graph[reference - 1][i - 1] for i in self.sites)
        require(any(self.flag), "The reference must have three orthonormal branches")
        self.zero = ((0,) * len(self.sites),) * 2
        self.cut_size = len(graph) // 2

    def lift(self, cut):
        return {self.sites.index(i) for i in cut}

    def labels(self, cut):
        for values in product(range(3), repeat=len(cut)):
            label = [0] * len(self.sites)
            for site, value in zip(sorted(cut), values):
                label[site] = value
            yield tuple(label)

    def compressions(self, cut):
        """Return every nonzero M_E supported in cut, using the graph characters."""
        result = {}
        outside = set(range(len(self.sites))) - cut
        for x in self.labels(cut):
            ax = tuple(dot(row, x) % 3 for row in self.adjacency)
            quadratic = 2 * dot(ax, x) % 3
            gx = dot(self.flag, x)
            for difference in range(3):
                z = tuple((a + difference * g) % 3 for a, g in zip(ax, self.flag))
                if any(z[i] for i in outside):
                    continue
                result[x, z] = tuple(
                    (i, (i - difference) % 3, (-quadratic - i * gx) % 3)
                    for i in range(3)
                )
        return result

    def scale(self, cut):
        return 3 ** (1 + 2 * len(cut) - len(self.sites))


def diagonal_statistics(graph, cut, coefficients):
    scale = graph.scale(cut)
    accumulated = defaultdict(dict)
    for a, left in coefficients.items():
        for b, right in coefficients.items():
            add_product(accumulated, add_label(a, b), left, right, -dot(a[1], b[0]))

    norm = sum(
        len(entries) for label, entries in coefficients.items() if label != graph.zero
    )
    low = sum(
        0 < len(support(label)) < graph.cut_size for label in coefficients
    )
    trace_failures = 0
    for label, entries in coefficients.items():
        diagonal = [phase for i, j, phase in entries if i == j]
        if len(support(label)) == graph.cut_size and diagonal and len(set(diagonal)) != 3:
            trace_failures += 1
    mismatches = 0
    for label in accumulated.keys() | coefficients.keys():
        actual = {key: pair for key, pair in accumulated[label].items() if pair != (0, 0)}
        expected = {
            (i, j): (scale * OMEGA[phase][0], scale * OMEGA[phase][1])
            for i, j, phase in coefficients.get(label, ())
        }
        mismatches += actual != expected
    return {
        "nonzero_coefficients": len(coefficients),
        "convolution_mismatches": mismatches,
        "nonidentity_squared_norm": norm,
        "low_weight_compression_failures": low,
        "full_weight_trace_failures": trace_failures,
    }


def cross_statistics(graph, left_cut, middle_cut):
    coefficients = graph.compressions(left_cut | middle_cut)
    # Translating both endpoints and the intermediary by a common Weyl
    # label preserves the residual up to phases. One row per coset suffices.
    endpoints = left_cut - middle_cut
    scale = graph.scale(middle_cut)
    rows = 0
    mismatches = 0
    for a in product(graph.labels(endpoints), repeat=2):
        rows += 1
        actual = defaultdict(dict)
        expected = {}
        for b, left in coefficients.items():
            intermediary = add_label(a, b)
            phase = -dot(a[1], b[0])
            if support(intermediary) <= left_cut:
                expected[intermediary] = {
                    (i, j): (scale * OMEGA[(e + phase) % 3][0], scale * OMEGA[(e + phase) % 3][1])
                    for i, j, e in left
                }
            if not support(intermediary) <= middle_cut:
                continue
            for c, right in coefficients.items():
                endpoint = add_label(intermediary, c)
                if support(endpoint) <= left_cut:
                    add_product(actual, endpoint, left, right, phase - dot(intermediary[1], c[0]))
        for label in actual.keys() | expected.keys():
            nonzero = {key: pair for key, pair in actual[label].items() if pair != (0, 0)}
            mismatches += nonzero != expected.get(label, {})
    return {"representative_rows": rows, "mismatched_blocks": mismatches}


def run_control(graph, reference, pairs, expected_bad):
    conditional = ConditionalGraph(graph, reference)
    bad = set(expected_bad)
    failures = {name: [] for name in ("convolution_mismatches", "low_weight_compression_failures",
                                    "full_weight_trace_failures")}
    profiles = Counter()
    cuts = list(combinations(conditional.sites, conditional.cut_size))
    for cut in cuts:
        local = conditional.lift(cut)
        complement = tuple(i for i in conditional.sites if i not in cut)
        stats = diagonal_statistics(conditional, local, conditional.compressions(local))
        for name in failures:
            if stats[name]:
                failures[name].append(cut)
        require(bool(stats["convolution_mismatches"]) == (complement in bad),
                f"Unexpected tight-frame result for reference {reference}, cut {cut}")
        require(bool(stats["full_weight_trace_failures"]) == (cut in bad),
                f"Unexpected trace condition for reference {reference}, cut {cut}")
        condition1_fails = any(
            len(set(bad_cut) & set(cut)) == conditional.cut_size - 1 and reference in bad_cut
            for bad_cut in bad
        )
        require(bool(stats["low_weight_compression_failures"]) == condition1_fails,
                f"Unexpected compression condition for reference {reference}, cut {cut}")
        if complement not in bad:
            require(stats["nonidentity_squared_norm"] == 3 * (conditional.scale(local) - 1),
                    f"Unexpected coefficient norm for reference {reference}, cut {cut}")
        profiles[tuple(stats[name] for name in DIAGONAL_FIELDS)] += 1
    cross = []
    for left, middle in pairs:
        stats = cross_statistics(conditional, conditional.lift(left), conditional.lift(middle))
        complement = tuple(i for i in conditional.sites if i not in middle)
        require(bool(stats["mismatched_blocks"]) == (complement in bad),
                f"Unexpected adjacent-frame result for reference {reference}, pair {(left, middle)}")
        cross.append({"left": left, "middle": middle, **stats})
    return {
        "reference": reference,
        "cuts_checked": len(cuts),
        "diagonal_profiles": [
            {**dict(zip(DIAGONAL_FIELDS, values, strict=True)), "cuts": count}
            for values, count in sorted(profiles.items())
        ],
        "failure_cuts": failures,
        "adjacent_frames": cross,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    wheel = wheel_graph()
    dahbi = tuple(tuple(map(int, row)) for row in DAHBI_GRAPH)
    require(not bad_cuts(wheel), "Six-qutrit wheel should pass all balanced cuts")
    require(tuple(bad_cuts(dahbi)) == DAHBI_BAD_CUTS, "Dahbi profile differs from its source")
    require(not short_stabilizer_supports(wheel), "Wheel has a short stabilizer")
    require(short_stabilizer_supports(dahbi) == Counter({cut: 2 for cut in DAHBI_BAD_CUTS}),
            "Independent stabilizer-label enumeration differs from the Dahbi profile")
    report = {
        "ame_6_3": run_control(wheel, 1, [((2, 3, 4), (2, 3, 5))], ()),
        "dahbi_11_3": [
            run_control(dahbi, 1, [((2, 3, 4, 5, 6), (2, 3, 4, 5, 7))], DAHBI_BAD_CUTS),
            run_control(dahbi, 3, [
                ((4, 5, 8, 9, 10), (4, 5, 9, 10, 11)),
                ((4, 5, 8, 9, 10), (4, 5, 6, 9, 10)),
            ], DAHBI_BAD_CUTS),
        ],
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({
        "ame_6_3_cuts_checked": report["ame_6_3"]["cuts_checked"],
        "dahbi_11_3_cuts_checked": sum(control["cuts_checked"] for control in report["dahbi_11_3"]),
        "adjacent_frames_checked": sum(len(control["adjacent_frames"]) for control in
                                       [report["ame_6_3"], *report["dahbi_11_3"]]),
        "controls_match": True,
    }))


if __name__ == "__main__":
    main()
