"""Impose larger-marginal bounds and price exact four-copy Gram inequalities."""

import argparse
from collections import defaultdict
from fractions import Fraction
import gzip
import json
from math import comb, gcd, sqrt
from pathlib import Path

from four_copy_conditioned_moments import conditioned_model
from four_copy_overlap_grams import (
    all_blocks, evaluate, gram_report, integral_inequality, is_psd, overlap_inequalities,
    overlap_rows, solve, verify_overlap,
)
from four_copy_pair_moments import N, save_artifact, swap_probability


def marginal_inequalities(overlaps):
    rows = []
    probabilities = [swap_probability(i) for i in range(N + 1)]
    for plus in range(N + 1):
        for minus in range(N - plus + 1):
            if plus + minus <= 5:
                continue
            outside = N - plus - minus
            sizes = list(range(minus % 2, outside + 1, 2))
            bound = Fraction(-1, 3**(2*outside))
            for i in sizes:
                terms = {}
                for j in sizes:
                    for c in range(max(0, i+j-outside), min(i, j) + 1):
                        m = (N-i-j-minus+c, j-c, i-c, minus+c)
                        terms[m, plus, minus] = -comb(i, c) * comb(outside-i, j-c) * probabilities[j+minus]
                rows.append(integral_inequality(overlaps, terms, bound))
    return rows


def quadratic_terms(block, vector):
    terms = defaultdict(int)
    for i, first in enumerate(vector):
        for j, second in enumerate(vector):
            for key, coefficient in block[i][j].items():
                terms[key] += first * second * coefficient
    return {key: c for key, c in terms.items() if c}


def primitive_vector(vector):
    divisor = gcd(*vector)
    return tuple(v // divisor for v in vector) if divisor else tuple(vector)


class CuttingPlanes:
    def __init__(self, overlaps):
        self.overlaps = overlaps
        self.blocks = {label: (sizes, block) for label, sizes, block in all_blocks()}
        self.seen = set()
        self.cuts = []

    def add(self, label, vector):
        vector = primitive_vector(vector)
        if next((x for x in vector if x), 0) < 0:
            vector = tuple(-x for x in vector)
        key = label, vector
        if key in self.seen:
            return None
        self.seen.add(key)
        _, block = self.blocks[label]
        row = integral_inequality(self.overlaps, quadratic_terms(block, vector))
        if not row[0]:
            return None
        self.cuts.append([list(label), list(vector)])
        return row

    def price(self, approximate, exact=None):
        import numpy as np

        vals = {key: sum(c * approximate[i] for i, c in row.items()) / float(denom)
                for key, (row, denom) in self.overlaps.items()}
        new = []
        negative = 0
        below = 0.0
        for label, (sizes, block) in self.blocks.items():
            plus, minus, degree = label
            outside = N - plus - minus
            norm = np.array([sqrt(2**degree * comb(outside - 2*degree, i-degree)) for i in sizes])
            actual = np.array([[sum(c * vals[k] for k, c in entry.items()) for entry in row]
                               for row in block])
            eigenvalues, vectors = np.linalg.eigh((actual / norm[:, None]) / norm)
            below = min(below, float(eigenvalues[0]))
            for index in np.flatnonzero(eigenvalues < -1e-8):
                negative += 1
                vector = vectors[:, index] / norm
                integers = tuple(map(int, np.rint(2000 * vector / max(abs(vector)))))
                if exact is not None:
                    row, _ = integral_inequality(self.overlaps, quadratic_terms(block, integers))
                    if evaluate(row, exact) >= 0:
                        continue
                row = self.add(label, integers)
                if row is not None:
                    new.append(row)
        print(json.dumps({"negative_eigenvalues": negative, "lowest_normalized_eigenvalue": below,
                          "new_rational_cuts": len(new)}), flush=True)
        return new


def cuts_from_artifact(overlaps, cut_data):
    blocks = {label: block for label, _, block in all_blocks()}
    result = []
    for label, vector in cut_data:
        block = blocks[tuple(label)]
        if len(vector) != len(block) or not any(vector) or any(type(v) is not int for v in vector):
            raise ValueError("Invalid quadratic test vector")
        result.append(integral_inequality(overlaps, quadratic_terms(block, vector)))
    return result


def centered_blocks_report(values, overlaps):
    """Test the additional trace-one rank-one lower bound."""
    values_by_key = {key: evaluate(row, values) / denom for key, (row, denom) in overlaps.items()}
    checked = failed = 0
    for (plus, minus, degree), sizes, block in all_blocks():
        if degree:
            continue  # The alternating-pair vectors have zero coordinate sum.
        outside = N - plus - minus
        dimension = 6**plus * 3**minus
        layer_sizes = [comb(outside, n) for n in sizes]
        centered = [
            [sum(c * values_by_key[key] for key, c in entry.items())
             - Fraction(layer_sizes[i] * layer_sizes[j], dimension)
             for j, entry in enumerate(row)]
            for i, row in enumerate(block)
        ]
        checked += 1
        failed += not is_psd(centered)
    return {"centered_degree_zero_blocks": checked, "non_psd_centered_degree_zero_blocks": failed}


def verify_artifact(artifact, counts, rhs, columns, overlaps, base, marginal):
    certificate = artifact["certificate"]
    values = {int(i): Fraction(w) for i, w in certificate["weights"]}
    gram_cuts = cuts_from_artifact(overlaps, artifact["cuts"])
    applied = artifact["applied_cuts"]
    if type(applied) is not int or not 0 <= applied <= len(gram_cuts):
        raise ValueError("Invalid number of imposed cuts")
    active_cuts = gram_cuts[:applied]
    report = verify_overlap(certificate, counts, rhs, columns, base + marginal + active_cuts)
    tail = gram_report(values, overlaps)
    if tail["marginal_upper_violations"]:
        raise ValueError("Larger-marginal inequality violated")
    return {**report, **tail, **centered_blocks_report(values, overlaps),
            "gram_cuts_verified": len(active_cuts)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--seed", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--seconds", type=int, default=170)
    parser.add_argument("--rounds", type=int, default=5)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    counts, rhs, columns, _, _ = conditioned_model()
    overlaps = overlap_rows(counts)
    base = overlap_inequalities(overlaps)
    marginal = marginal_inequalities(overlaps)
    if args.verify:
        artifact = json.loads(gzip.decompress(args.artifact.read_bytes()))
    else:
        import numpy as np

        engine = CuttingPlanes(overlaps)
        cuts = []
        for label, sizes, _ in all_blocks():
            for i in range(len(sizes)):
                row = engine.add(label, tuple(int(i == j) for j in range(len(sizes))))
                if row is not None:
                    cuts.append(row)
        exact = None
        if args.seed:
            seed_artifact = json.loads(gzip.decompress(args.seed.read_bytes()))
            if args.resume:
                for label, vector in seed_artifact["cuts"]:
                    row = engine.add(tuple(label), tuple(vector))
                    if row is not None:
                        cuts.append(row)
            exact = {int(i): Fraction(w) for i, w in seed_artifact["certificate"]["weights"]}
            approximate = np.array([float(exact.get(i, 0)) for i in range(len(counts))])
            cuts.extend(engine.price(approximate, exact))
        status, certificate = solve(counts, rhs, columns, base + marginal + cuts, args.seconds,
                                    cut=engine.price, rounds=args.rounds, warm_weights=exact if args.resume else None)
        applied = status.get("recovered_row_count", len(base) + len(marginal)) - len(base) - len(marginal)
        artifact = {"solver": status, "certificate": certificate, "cuts": engine.cuts, "applied_cuts": applied}
        save_artifact(args.artifact, artifact)
        print(json.dumps(status), flush=True)
    if artifact["certificate"] is not None:
        print(json.dumps(verify_artifact(artifact, counts, rhs, columns, overlaps, base, marginal)), flush=True)
    elif args.verify:
        raise SystemExit("No exact certificate is stored")


if __name__ == "__main__":
    main()
