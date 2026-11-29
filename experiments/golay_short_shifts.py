"""Check exact low-weight Weyl character coverage for short Golay shifts."""

import argparse
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path


SITES = 11
DIMENSION = 6
GENERATOR = (2, 0, 1, 2, 1, 1)
CHARACTERS = 3 ** DIMENSION


def character(word):
    value = 0
    for start in range(DIMENSION):
        dot = sum(generator * word[start + offset] for offset, generator in enumerate(GENERATOR))
        value = 3 * value + dot % 3
    return value


def ambient_labels():
    labels = []
    for weight in range(6):
        for support in combinations(range(SITES), weight):
            mask = sum(1 << i for i in support)
            for coefficients in product((1, 2), repeat=weight):
                word = [0] * SITES
                for i, coefficient in zip(support, coefficients):
                    word[i] = coefficient
                labels.append((mask, word, character(word)))
    if len(labels) != 21627 or sum(encoded == 0 for _, _, encoded in labels) != 1:
        raise ValueError("Unexpected low-weight label distribution")
    return labels


def coverage(labels, sites):
    mask = sum(1 << i for i in sites)
    phase_patterns = [0] * CHARACTERS
    for label_mask, word, encoded in labels:
        if (mask | label_mask).bit_count() <= 5:
            phase = 0
            for i in sites:
                phase = phase * 3 + word[i]
            phase_patterns[encoded] |= 1 << phase
    return phase_patterns


def extension_counts(patterns, shift):
    phases = [sum(a * b for a, b in zip(shift, digits)) % 3
              for digits in product(range(3), repeat=len(shift))]
    phase_masks = [sum(1 << i for i, phase in enumerate(phases) if phase == r) for r in range(3)]
    return sum(bool(pattern & mask) for pattern in patterns for mask in phase_masks)


def check():
    labels = ambient_labels()
    result = {}
    for size in (1, 2):
        covered = Counter()
        extended = Counter()
        for sites in combinations(range(SITES), size):
            patterns = coverage(labels, sites)
            covered[sum(bool(mask) for mask in patterns)] += 1
            for shift in product((1, 2), repeat=size):
                extended[extension_counts(patterns, shift)] += 1
        result[str(size)] = {"code_characters_covered_by_support_count": dict(covered),
                             "line_extension_characters_covered_by_shift_count": dict(extended)}
    return {"physical_phase_labels": len(labels), "code_character_count": CHARACTERS,
            "line_extension_character_count": 3 * CHARACTERS, "by_shift_weight": result}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    args = parser.parse_args()
    report = json.dumps(check(), indent=2, sort_keys=True) + "\n"
    if args.verify is not None:
        if json.loads(args.verify.read_text()) != json.loads(report):
            raise ValueError("The archived coverage report does not match exact enumeration")
    else:
        args.output.write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
