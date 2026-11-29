"""Test whether exact Fourier kernels force a positive short-shift overlap."""

import argparse
from itertools import combinations, product
import json
from pathlib import Path

from golay_short_shifts import CHARACTERS, DIMENSION, GENERATOR, ambient_labels


ROOTS = ((1, 0), (0, 1), (-1, -1))
ZERO = (0, 0)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def subtract(a, b):
    return a[0] - b[0], a[1] - b[1]


def product_eisenstein(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1]


def conjugate(a):
    return a[0] - a[1], -a[1]


def determinant(rows):
    a, b, c = rows
    positive = add(product_eisenstein(a[0], product_eisenstein(b[1], c[2])),
                   product_eisenstein(a[1], product_eisenstein(b[2], c[0])))
    positive = add(positive, product_eisenstein(a[2], product_eisenstein(b[0], c[1])))
    negative = add(product_eisenstein(a[2], product_eisenstein(b[1], c[0])),
                   product_eisenstein(a[1], product_eisenstein(b[0], c[2])))
    negative = add(negative, product_eisenstein(a[0], product_eisenstein(b[2], c[1])))
    return subtract(positive, negative)


def quotient(word):
    work = list(word)
    for start in reversed(range(6)):
        leading = work[start + 5]
        for j, coefficient in enumerate(GENERATOR):
            work[start + j] = (work[start + j] - leading * coefficient) % 3
    return sum(x * 3**i for i, x in enumerate(work[:5]))


def representatives(labels):
    result = {quotient(word): word for mask, word, _ in labels if mask.bit_count() <= 2}
    if len(result) != 243:
        raise ValueError("Short representatives do not cover the quotient")
    return result


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def kernel(phase_rows):
    """Return a null vector, None for full rank, or False for rank below three."""
    if len(phase_rows) >= 10:
        return None
    rows = [tuple(ROOTS[x] for x in phase) for phase in sorted(phase_rows)]
    for triple in combinations(rows, 3):
        cofactors = tuple(determinant([row[:i] + row[i + 1:] for row in triple]) for i in range(4))
        if all(c == ZERO for c in cofactors):
            continue
        vector = tuple(c if i % 2 == 0 else (-c[0], -c[1]) for i, c in enumerate(cofactors))
        for row in rows:
            total = ZERO
            for coefficient, value in zip(row, vector):
                total = add(total, product_eisenstein(coefficient, value))
            if total != ZERO:
                return None
        return vector
    return False


def unique_edges(coset_words, representatives):
    differences = {}
    for i, j in product(range(4), repeat=2):
        if i != j:
            diff = quotient([(y - x) % 3 for x, y in zip(coset_words[i], coset_words[j])])
            differences.setdefault(diff, []).append((i, j))
    for diff, pairs in differences.items():
        if len(pairs) == 1 and pairs[0][0] < pairs[0][1]:
            i, j = pairs[0]
            g = tuple((x + step - y) % 3 for x, step, y in zip(coset_words[i], representatives[diff], coset_words[j]))
            if quotient(g):
                raise ValueError("A quotient shift did not lift to the Golay code")
            yield i, j, g


def opposite(character):
    opposite_character = 0
    for i in range(DIMENSION):
        character, digit = divmod(character, 3)
        opposite_character += (-digit % 3) * 3**i
    return opposite_character


def mass_certificate(kernels, signs):
    """Check the hypotheses forcing equal masses and a single active ray."""
    characters = sorted(kernels)
    rays = [h for h in characters if h < opposite(h)]
    conjugate_pairs = {signed for h in rays for signed in (h, opposite(h))} == set(characters)
    one_or_two_rays = conjugate_pairs and 1 <= len(rays) <= 2
    norms = {h: [a*a - a*b + b*b for a, b in kernels[h]] for h in characters}
    equal_nonzero_norms = all(values[0] > 0 and len(set(values)) == 1 for values in norms.values())
    unique_edges_match = sorted(i for row in signs for i in row["edge"]) == [0, 1, 2, 3]
    half_negative = all(row["twice_real_coefficients"] == [-norms[h][0] for h in characters] for row in signs)
    verified = one_or_two_rays and equal_nonzero_norms and unique_edges_match and half_negative
    return {"character_ray_representatives": rays, "equal_nonzero_cofactor_norms": equal_nonzero_norms,
            "unique_edges_are_a_perfect_matching": unique_edges_match,
            "shift_real_coefficient_is_minus_half_norm": half_negative, "verified": verified}


def check(path, certify_masses=False):
    prior = json.loads(path.read_text())
    labels = ambient_labels()
    reps = representatives(labels)
    results = []
    for entry in prior["remaining_representatives"]:
        ids = [0, *entry["offsets"]]
        words = [reps[i] for i in ids]
        phases = [set() for _ in range(CHARACTERS)]
        frequency_label = {}
        for _, b, h in labels:
            phases[h].add((0, *(dot(b, word) for word in words[1:])))
            frequency_label[h] = b
        low_rank = []
        kernels = {}
        for h in range(1, CHARACTERS):
            vector = kernel(phases[h])
            if vector is False:
                low_rank.append(h)
            elif vector is not None:
                kernels[h] = vector
        if low_rank:
            results.append({"offsets": ids[1:], "low_rank_labels": low_rank, "positive_edges": []})
            continue
        flat = sum(1 << i for i in range(4) if all(vector[i] == ZERO for vector in kernels.values()))
        if flat != entry["flat_mask"]:
            raise ValueError("Cofactor calculation disagrees with the rank screen")
        positive, signs = [], []
        for i, j, displacement in unique_edges(words, reps):
            real_parts = []
            for h, vector in sorted(kernels.items()):
                pair = product_eisenstein(vector[i], conjugate(vector[j]))
                a, b = product_eisenstein(pair, ROOTS[dot(frequency_label[h], displacement)])
                real_parts.append(2 * a - b)
            if all(value >= 0 for value in real_parts):
                positive.append([i, j])
            signs.append({"edge": [i, j], "twice_real_coefficients": real_parts})
        result = {"offsets": ids[1:], "deficient_characters": sorted(kernels),
                  "shift_coefficients": signs, "positive_edges": positive}
        if certify_masses and not positive:
            result["mass_certificate"] = mass_certificate(kernels, signs)
        results.append(result)
    report = {"representatives": len(results), "excluded_by_positive_overlap": sum(bool(x["positive_edges"]) for x in results),
              "cases": results}
    if certify_masses:
        report["excluded_by_mass_certificate"] = sum(row.get("mass_certificate", {}).get("verified", False)
                                                    for row in results)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior", type=Path)
    outputs = parser.add_mutually_exclusive_group(required=True)
    outputs.add_argument("--output", type=Path)
    outputs.add_argument("--verify", type=Path)
    parser.add_argument("--certify-masses", action="store_true")
    args = parser.parse_args()
    report = check(args.prior, args.certify_masses)
    if args.verify is not None:
        if json.loads(args.verify.read_text()) != report:
            raise ValueError("The archived overlap report does not match exact verification")
    else:
        args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "cases"}, sort_keys=True))


if __name__ == "__main__":
    main()
