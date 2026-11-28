"""Construct a positive three-copy extension from charge-orbit superpositions."""

import argparse
from collections import Counter
from fractions import Fraction
from math import comb, factorial, prod
from itertools import combinations
from functools import lru_cache
import json
from pathlib import Path

from three_copy_relaxation import K, LOCAL_RANKS, N, compositions

PAIR_LABELS = ((0, 0), (1, 1), (2, 2), (2, 3), (3, 2), (3, 3))
PAIR_INDEX = {labels: index for index, labels in enumerate(PAIR_LABELS)}
FIVE_CUTS = tuple((cut, frozenset(cut)) for cut in combinations(range(N), K))


def pair_compositions(total):
    for t in range(total + 1):
        for a in range(total - t + 1):
            for charges in compositions(total - t - a):
                yield (t, a, *charges)


def flip(word):
    return tuple(label if label < 2 else 5 - label for label in word)


def orbit_vector(word, antisymmetric):
    reflected = flip(word)
    if reflected == word:
        if antisymmetric % 2:
            raise ValueError("Uncharged odd antisymmetric count")
        return [(word, 1)]
    return [(word, 1), (reflected, (-1)**antisymmetric)]


def pair_counts(row, col):
    counts = [0] * 6
    for pair in zip(row, col):
        counts[PAIR_INDEX[pair]] += 1
    return tuple(counts)


def legal_counts(counts, sign):
    if len(counts) != 6 or any(type(c) is not int or c < 0 for c in counts):
        return False
    t, a, pp, pm, mp, mm = counts
    if sum(counts) != N or (pp + pm - mp - mm) % 3 or (pp + mp - pm - mm) % 3:
        return False
    if sign == 0:
        return pm + mp == 0 and (pp + mm > 0 or a % 2 == 0)
    return sign in (-1, 1) and pm + mp > 0 and pp + mm > 0


def superposition(counts, sign):
    pairs = [label for label, count in zip(PAIR_LABELS, counts) for _ in range(count)]
    first, second = zip(*pairs)
    vector = orbit_vector(first, counts[1])
    if sign:
        vector += [(word, sign * phase) for word, phase in orbit_vector(second, counts[1])]
    return vector


def full_pair_coefficients(counts, sign):
    vector = superposition(counts, sign)
    scale = 4 // len(vector)
    full = Counter()
    for row, row_phase in vector:
        for col, col_phase in vector:
            full[pair_counts(row, col)] += scale * row_phase * col_phase
    return full


@lru_cache(maxsize=None)
def equations():
    observed = list(pair_compositions(K))
    rhs = []
    for t, a, pp, pm, mp, mm in observed:
        target = Fraction(0)
        if pm + mp == 0:
            counts = (t, a, pp, mm)
            multiplicity = factorial(K) // prod(factorial(i) for i in counts)
            numerator = 4 * comb(N, K) * multiplicity * prod(
                rank**count for rank, count in zip(LOCAL_RANKS, counts)
            )
            target = Fraction(numerator, sum(LOCAL_RANKS)**K)
        rhs.append(target)
    return observed, rhs


@lru_cache(maxsize=None)
def marginal_counts(full):
    # A pair must agree at every traced-out site. All charge mismatches
    # therefore have to be among the observed sites.
    return tuple(
        prod(comb(n, k) for n, k in zip(full, observed))
        if full[3:5] == observed[3:5] else 0
        for observed in equations()[0]
    )


def column_for(counts, sign):
    entries = [0] * len(equations()[0])
    for full, coefficient in full_pair_coefficients(counts, sign).items():
        if coefficient:
            entries = [value + coefficient * count
                       for value, count in zip(entries, marginal_counts(full))]
    return tuple(entries)


def literal_column_for(counts, sign):
    """Trace every complement directly, independently of the LP's count formula."""
    vector = superposition(counts, sign)
    scale = 4 // len(vector)
    totals = Counter()
    for row, left in vector:
        for col, right in vector:
            mismatches = {index for index, (a, b) in enumerate(zip(row, col)) if a != b}
            for cut, selected in FIVE_CUTS:
                if mismatches.issubset(selected):
                    observed = pair_counts(tuple(row[i] for i in cut), tuple(col[i] for i in cut))
                    totals[observed] += scale * left * right
    return tuple(totals[observed] for observed in equations()[0])


def verify(certificate):
    totals = [Fraction(0)] * len(equations()[0])
    normalization = Fraction(0)
    seen = set()
    for entry in certificate["terms"]:
        counts, sign, weight = tuple(entry["counts"]), entry["sign"], Fraction(entry["weight"])
        if not legal_counts(counts, sign) or weight <= 0 or (counts, sign) in seen:
            raise ValueError("Invalid positive generator or weight")
        seen.add((counts, sign))
        normalization += weight
        totals = [value + weight * coefficient
                  for value, coefficient in zip(totals, literal_column_for(counts, sign))]
    if normalization != 1 or totals != equations()[1]:
        raise ValueError("Normalization or a marginal identity failed")
    return {
        "verified": True, "equations": len(totals), "positive_generators": len(seen),
        "two_orbit_generators": sum(sign != 0 for _, sign in seen),
    }


@lru_cache(maxsize=1)
def generator_columns():
    generators = {}
    for counts in pair_compositions(N):
        for sign in (0, -1, 1):
            if legal_counts(counts, sign):
                generators.setdefault(column_for(counts, sign), (counts, sign))
    return generators


def find():
    # Numerical feasibility selects columns. Only a rational, verified solution
    # on the selected support becomes a witness.
    import numpy as np
    from scipy.optimize import linprog
    from sympy import Matrix

    generators = generator_columns()
    rhs = equations()[1]
    columns = list(generators)
    matrix = np.asarray(columns, dtype=np.int32).T
    nonzero = np.flatnonzero(np.any(matrix, axis=1))
    if any(target and not np.any(matrix[i]) for i, target in enumerate(rhs)):
        return None, {"unrepresented_target": True}
    # Rescale rows without changing the exact rational system.
    lhs = matrix[nonzero]
    magnitude = np.max(np.abs(lhs), axis=1)
    result = linprog(
        np.zeros(len(columns)), A_eq=lhs / magnitude[:, None],
        b_eq=[float(rhs[i]) / scale for i, scale in zip(nonzero, magnitude)], method="highs",
    )
    details = {"generators": len(columns), "constraints": len(nonzero),
               "solver_status": int(result.status), "message": result.message}
    if not result.success:
        return None, details
    for threshold in (1e-9, 1e-12, 0):
        support = [i for i, value in enumerate(result.x) if value > threshold]
        try:
            values, free = Matrix(lhs[:, support].tolist()).gauss_jordan_solve(
                Matrix([rhs[i] for i in nonzero])
            )
        except ValueError:
            continue
        if len(free) or any(value < 0 for value in values):
            continue
        terms = []
        for i, value in zip(support, values):
            if value:
                counts, sign = generators[columns[i]]
                terms.append({"counts": list(counts), "sign": sign, "weight": str(value)})
        certificate = {"terms": terms}
        return certificate, {**details, **verify(certificate)}
    return None, {**details, "exact_recovery": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--find", type=Path)
    action.add_argument("--verify", type=Path)
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify(json.loads(args.verify.read_text())), sort_keys=True))
        return 0
    certificate, status = find()
    print(json.dumps(status, sort_keys=True))
    if certificate is None:
        return 1
    args.find.write_text(json.dumps(certificate, separators=(",", ":")) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
