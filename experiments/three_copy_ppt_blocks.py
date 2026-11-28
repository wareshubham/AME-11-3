"""Exact block entries of the full-copy partial transpose of a filtered extension."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from math import factorial, lcm, prod
from pathlib import Path

from three_copy_coherences import N, PAIR_LABELS, pair_counts
from three_copy_ppt_pricing import build_model, full_pair_types, verify, weighted_features
from three_copy_ppt_screen import LOCAL_WORDS, TABLE


def local_vectors():
    a = {(i, 0, i): 1 for i in range(3)}
    b = {(0, i, i): 1 for i in range(3)}
    plus = {x: a.get(x, 0) + b.get(x, 0) for x in a.keys() | b.keys()}
    minus = {x: a.get(x, 0) - b.get(x, 0) for x in a.keys() | b.keys()}
    return ({(0, 0, 1): 1}, {(0, 1, 2): 1, (1, 0, 2): -1}, plus, minus)


def transposed_permutation_element(left, right, permutation):
    total = 0
    for col in LOCAL_WORDS:
        row = tuple(col[i] for i in permutation)
        total += left.get((row[0], row[1], col[2]), 0) * right.get(
            (col[0], col[1], row[2]), 0
        )
    return total


def local_transform():
    """Rows 3 and 4 record the coefficient of 1 + 2 omega, not the entry itself."""
    vectors = local_vectors()
    entries = []
    for bra, ket in PAIR_LABELS:
        left, right = vectors[bra], vectors[ket]
        parity = (-1)**ket
        def element(perm):
            return transposed_permutation_element(left, right, perm)

        identity = element((0, 1, 2))
        cycle = element((2, 0, 1))
        inverse = element((1, 2, 0))
        perm_values = [(perm, element(perm)) for perm in permutations(range(3))]
        sym = Fraction(sum(value for _, value in perm_values), 60)
        anti = Fraction(sum(
            (-1)**sum(perm[i] > perm[j] for i, j in combinations(range(3), 2)) * value
            for perm, value in perm_values
        ), 6)
        if bra == ket:
            assert cycle == inverse
            plus = minus = Fraction(identity - cycle, 24)
            row = (sym, anti, plus, parity * plus, parity * minus, minus)
            norm = sum(value**2 for value in left.values())
            assert row == tuple(norm * value for value in TABLE[bra])
        else:
            assert identity == 0 and cycle == -inverse and sym == anti == 0
            plus = Fraction(-cycle, 24)
            minus = -plus
            row = (Fraction(0), Fraction(0), plus, parity * plus, parity * minus, minus)
        entries.append(row)
    return tuple(entries)


TRANSFORM = local_transform()
SCALE = lcm(*(value.denominator for row in TRANSFORM for value in row))
INTEGER_TRANSFORM = tuple(tuple(int(SCALE * value) for value in row) for row in TRANSFORM)


def transform(source, max_contractions):
    denominator = lcm(*(value.denominator for value in source))
    totals = defaultdict(int)
    for full, value in zip(full_pair_types(), source):
        if not value:
            continue
        coefficients = {(0, 0, 0, 0, 0, 0): int(value * denominator)}
        for label, count in enumerate(full):
            for _ in range(count):
                following = defaultdict(int)
                for powers, coefficient in coefficients.items():
                    contraction_count = sum(powers[2:])
                    for row, table in enumerate(INTEGER_TRANSFORM):
                        if table[label] and (row < 2 or contraction_count < max_contractions):
                            shifted = list(powers)
                            shifted[row] += 1
                            following[tuple(shifted)] += table[label] * coefficient
                coefficients = following
        for target, coefficient in coefficients.items():
            totals[target] += coefficient
    return totals, 4 * denominator * SCALE**N


def matrix_element(row, col, features):
    counts = pair_counts(row, col)
    off_diagonal_count = counts[3] + counts[4]
    assert off_diagonal_count % 2 == 0
    totals, denominator = features
    arrangements = factorial(N) // prod(factorial(count) for count in counts)
    return Fraction(totals[counts] * (-3)**(off_diagonal_count // 2), arrangements * denominator)


def distinct_assignments(counts):
    word = [0] * N

    def fill(label, remaining):
        if label == len(counts) - 1:
            for position in remaining:
                word[position] = label
            yield tuple(word)
            return
        for selected in combinations(remaining, counts[label]):
            for position in selected:
                word[position] = label
            yield from fill(label + 1, tuple(i for i in remaining if i not in selected))

    yield from fill(0, tuple(range(N)))


def direct_matrix_element(row, col, source):
    counts = pair_counts(row, col)
    assignments = tuple(distinct_assignments(counts))
    total = Fraction(0)
    for full, coefficient in zip(full_pair_types(), source):
        if coefficient:
            labels = [j for j, count in enumerate(full) for _ in range(count)]
            total += coefficient * sum(
                prod(INTEGER_TRANSFORM[target][label] for target, label in zip(assignment, labels))
                for assignment in assignments
            )
    mismatches = counts[3] + counts[4]
    assert mismatches % 2 == 0
    return total * (-3)**(mismatches // 2) / (4 * SCALE**N * len(assignments))


def validate_direction(words):
    if len(words) != 2 or len(set(words)) != 2 or any(
        len(word) != N or not set(word).issubset(range(4)) or (word.count(1) + word.count(3)) % 2
        for word in words
    ):
        raise ValueError("Expected two distinct even-parity basis words")
    if tuple(min(label, 2) for label in words[0]) != tuple(min(label, 2) for label in words[1]):
        raise ValueError("Basis words are in different blocks")


def certify_minor(words, features):
    validate_direction(words)
    matrix = [[matrix_element(row, col, features) for col in words] for row in words]
    assert matrix[0][1] == matrix[1][0]
    determinant = matrix[0][0] * matrix[1][1] - matrix[0][1]**2
    if determinant < 0:
        return {
            "negative_principal_minor": True,
            "words": ["".join(map(str, word)) for word in words],
            "matrix": [[str(entry) for entry in row] for row in matrix],
            "determinant": str(determinant),
        }
    return None


def search(features, limit):
    for contractions in range(2, limit + 1):
        for antisym in range(N - contractions + 1):
            prefix = (0,) * (N - contractions - antisym) + (1,) * antisym
            words = [prefix + signs for signs in product((2, 3), repeat=contractions)
                     if (antisym + signs.count(3)) % 2 == 0]
            for pair in combinations(words, 2):
                result = certify_minor(pair, features)
                if result is not None:
                    return result
    return {"negative_principal_minor": False, "tested_contractions_at_most": limit}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("extension", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--find", type=Path)
    mode.add_argument("--verify", type=Path)
    parser.add_argument("--max-contractions", type=int, choices=range(2, N + 1), default=4)
    args = parser.parse_args()
    extension = json.loads(args.extension.read_text())
    model = build_model()
    verify(extension, model)
    source = weighted_features(extension, model, independent=args.verify is not None)
    if args.verify is not None:
        artifact = json.loads(args.verify.read_text())
        words = [tuple(map(int, word)) for word in artifact["words"]]
        validate_direction(words)
        limit = sum(label >= 2 for label in words[0])
        result = certify_minor(words, transform(source, limit))
        if result != artifact:
            raise ValueError("Negative-minor certificate disagrees with exact verification")
        for i, row in enumerate(words):
            for j, col in enumerate(words):
                if direct_matrix_element(row, col, source) != Fraction(artifact["matrix"][i][j]):
                    raise ValueError("Direct site averaging disagrees with the certificate")
        result = {**result, "direct_site_average": True}
    else:
        result = search(transform(source, args.max_contractions), args.max_contractions)
        if result["negative_principal_minor"]:
            args.find.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, sort_keys=True))
    return 0 if result["negative_principal_minor"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
