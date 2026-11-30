"""Exact Hilbert--Schmidt matrices of the compressed four-copy sector effects."""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import cache
import gzip
from itertools import permutations
import json
from math import gcd, isqrt, prod
from pathlib import Path

from four_copy_conditioned_moments import conditioned_model
from four_copy_full_gram_sdp import read_weights
from four_copy_pair_moments import N, compose, multinomial, save_artifact, sectors


SWAP_PAIR = (0, 1, 3, 2, 4, 5, 7, 6, 8)
DENOMINATOR = 24**2 * 16**N


def all_representations():
    identity = (0, 1, 2, 3)
    s, t = (1, 0, 2, 3), (0, 1, 3, 2)
    subgroup = (identity, s, t, compose(s, t))
    reps = (identity, (2, 3, 0, 1), (2, 1, 0, 3))
    group = set(permutations(range(4)))
    cosets = [{compose(compose(a, p), b) for a in subgroup for b in subgroup} for p in reps]
    if [len(c) for c in cosets] != [4, 4, 16] or set.union(*cosets) != group:
        raise ValueError("Incorrect double coset representatives")

    table = {(1, 1, 1, 1): (1, 3, 2, 3), (1, 1, 2): (1, 1, 0, -1),
             (2, 2): (1, -1, 2, -1), (1, 3): (1, 0, -1, 0), (4,): (1, -1, 0, 1)}

    def char(p):
        remaining = set(range(4))
        sizes = []
        while remaining:
            i = min(remaining)
            size = 0
            while i in remaining:
                remaining.remove(i)
                size += 1
                i = p[i]
            sizes.append(size)
        return table[tuple(sorted(sizes))]

    characters = {p: char(p) for p in group}
    signs = [[sign for irrep, sign, _, _ in sectors() if irrep == k] for k in range(4)]
    coefficient = []
    for sign in range(4):
        a, b = 1 - 2*(sign//2), 1 - 2*(sign % 2)
        coefficient.append((1, a, b, a*b))

    matrices = []
    for g in reps:
        for h in reps:
            current = []
            for irrep, available in enumerate(signs):
                current.append([
                    [sum(coefficient[i][u] * coefficient[j][v] *
                         characters[compose(compose(compose(a, g), b), h)][irrep]
                         for u, a in enumerate(subgroup) for v, b in enumerate(subgroup))
                     for j in available] for i in available])
            matrices.append(current)
    return matrices, [len(a)*len(b) for a in cosets for b in cosets]


def profile_blocks(counts):
    data = sectors()
    trace_table = list(zip(*(trace for _, _, _, trace in data)))
    matrices, weights = all_representations()
    positions = [tuple(i for i, e in enumerate(data) if e[0] == k) for k in range(4)]
    profiles = defaultdict(list)
    lookup = {n: i for i, (n, _) in enumerate(counts)}

    @cache
    def polynomial(pair, k, row):
        if not any(row):
            return {row: 1}
        sign = next(i for i, v in enumerate(row) if v)
        shorter = tuple(v - (i == sign) for i, v in enumerate(row))
        result = defaultdict(int)
        for powers, value in polynomial(pair, k, shorter).items():
            for j, coefficient in enumerate(matrices[pair][k][sign]):
                if coefficient:
                    result[tuple(v + (j == i) for i, v in enumerate(powers))] += coefficient * value
        return {c: v for c, v in result.items() if v}

    @cache
    def transition(k, row, column):
        factor = multinomial(row)
        return tuple(factor * polynomial(pair, k, row).get(column, 0) for pair in range(9))

    def counts_parts(n):
        return tuple(tuple(n[i] for i in pos) for pos in positions)

    for i, (n, _) in enumerate(counts):
        transpose = lookup[tuple(n[j] for j in SWAP_PAIR)]
        if i <= transpose:
            parts = counts_parts(n)
            a = tuple(sum(t) for t in parts)
            profiles[a].append((i, transpose, parts))

    for a, members in profiles.items():
        labels = [[i] if i == j else [i, j] for i, j, _ in members]
        # E_n and E_n' agree under exchange of the two copy pairs.
        # Multiply by orbit sizes to obtain the Gram of the aggregate effects.
        size = len(members)
        gram = [[0] * size for _ in range(size)]
        for i, (_, _, row) in enumerate(members):
            for j in range(i, size):
                column = members[j][2]
                terms = [transition(k, r, c) for k, (r, c) in enumerate(zip(row, column)) if a[k]]
                g = sum(w * prod(t[p] for t in terms) for p, w in enumerate(weights))
                g *= len(labels[i]) * len(labels[j])
                if g < 0:
                    raise ValueError("Trace of two positive effects should be nonnegative")
                gram[i][j] = gram[j][i] = g

        traces = [Fraction(sum(row), DENOMINATOR) for row in gram]
        rank = sum(traces)
        if rank < 1 or rank.denominator != 1:
            raise ValueError("Trace of the profile invariant projector is not a positive integer")
        for i, (atom, _, _) in enumerate(members):
            n = counts[atom][0]
            q = Fraction(sum(prod(v**m for v, m in zip(t, n)) for t in trace_table), 24 * 4**N)
            expected = q * len(labels[i]) * Fraction(multinomial(n), multinomial(a))
            if expected != traces[i]:
                raise ValueError(f"Effect trace disagrees with the one-projector trace at {n}")
        yield a, labels, gram, traces, int(rank)


def upper_sqrt(x, scale=2**24):
    if x < 0:
        raise ValueError("Negative squared bound")
    estimate = isqrt((x.numerator * scale**2) // x.denominator)
    bound = Fraction(estimate, scale)
    return bound if bound**2 == x else Fraction(estimate + 1, scale)


def exact_conditions(counts, seed, recorded=None):
    by_atom = defaultdict(list)
    if recorded is None:
        from flint import fmpz_mat
    else:
        for position, row in enumerate(recorded):
            if not row:
                raise ValueError("Empty stored relation")
            by_atom[row[0][0]].append((position, row))

    equations, caps = [], {}
    blocks = tested = violated = rank_one_profiles = 0
    cap_fails = 0
    four_standard_verified = False
    for profile, labels, gram, traces, rank in profile_blocks(counts):
        blocks += 1
        if rank == 1:
            rank_one_profiles += 1
            continue
        masses = [sum(seed.get(i, 0) for i in orbit) for orbit in labels]
        mass = sum(masses)
        if recorded is None:
            matrix, nullity = fmpz_mat(gram).nullspace()
            vectors = ([int(matrix[i, j]) for i in range(len(gram))] for j in range(nullity))
        else:
            rows = sorted(entry for orbit in labels for i in orbit for entry in by_atom[i])
            vectors = []
            for _, row in rows:
                coefficients = dict(row)
                vector = [coefficients.get(orbit[0], 0) for orbit in labels]
                restored = {i: v for orbit, v in zip(labels, vector) for i in orbit if v}
                if len(coefficients) != len(row) or restored != coefficients:
                    raise ValueError("Stored relation is not constant on a single profile's copy-pair orbits")
                vectors.append(vector)
        for values in vectors:
            common = gcd(*values)
            if not common:
                raise ValueError("Zero relation")
            values = [v // common for v in values]
            if any(sum(a*b for a, b in zip(r, values)) for r in gram):
                raise ValueError("Invalid exact nullspace vector")
            row = [[i, v] for orbit, v in zip(labels, values) for i in orbit if v]
            equations.append(row)
            tested += 1
            violated += sum(x*v for x, v in zip(masses, values)) != 0
        if profile == (7, 0, 4, 0):
            plus, minus = (7, 0, 0, 0, 4, 0, 0, 0, 0), (7, 0, 0, 0, 0, 4, 0, 0, 0)
            i = next(i for i, orbit in enumerate(labels) if counts[orbit[0]][0] == plus)
            j = next(i for i, orbit in enumerate(labels) if counts[orbit[0]][0] == minus)
            four_standard_verified = gram[i][i] - 2*gram[i][j] + gram[j][j] == 0
        for i, orbit in enumerate(labels):
            trace = traces[i]
            square = Fraction(gram[i][i], DENOMINATOR)
            limit = min(upper_sqrt(square),
                        (trace + upper_sqrt((rank-1) * (rank*square - trace**2))) / rank)
            if limit < min(Fraction(1), trace):
                for index in orbit:
                    caps[index] = str(limit / len(orbit))
                cap_fails += masses[i] > limit * mass

    return {"equations": equations, "bounds": [[i, c] for i, c in sorted(caps.items())],
            "report": {"representation_profiles": blocks, "rank_one_profiles": rank_one_profiles,
                       "additional_relations": tested, "violated_relations": violated,
                       "tightened_count_bounds": len(caps), "violated_orbit_bounds": cap_fails,
                       "four_standard_verified": four_standard_verified}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--seed", type=Path, required=True)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    counts, *_ = conditioned_model()
    existing = json.loads(gzip.decompress(args.artifact.read_bytes())) if args.verify else None
    report = exact_conditions(counts, read_weights(args.seed), existing["equations"] if existing else None)
    if args.verify:
        if existing != report:
            raise ValueError("Rerun disagrees with the stored exact profile analysis")
    else:
        save_artifact(args.artifact, report)
    print(json.dumps(report["report"]))


if __name__ == "__main__":
    main()
