"""Check low-weight character supports for a one-site Golay line extension."""

import argparse
from itertools import product
import json
from pathlib import Path

from golay_short_shifts import CHARACTERS, DIMENSION, SITES, ambient_labels, character


CHARACTER_VECTORS = tuple(product(range(3), repeat=DIMENSION))


def encode(digits):
    result = 0
    for digit in digits:
        result = 3 * result + digit
    return result


def negate(index):
    return encode((-digit) % 3 for digit in CHARACTER_VECTORS[index])


def minimum_weights(omitted):
    """Dynamic programming computes a cheapest label for each character."""
    costs = [SITES + 1] * CHARACTERS
    costs[0] = 0
    for site in range(SITES):
        if site == omitted:
            continue
        column = CHARACTER_VECTORS[character([int(i == site) for i in range(SITES)])]
        next_costs = costs.copy()
        for index, vector in enumerate(CHARACTER_VECTORS):
            for coefficient in (1, 2):
                target = encode((a + coefficient * b) % 3 for a, b in zip(vector, column))
                next_costs[target] = min(next_costs[target], costs[index] + 1)
        costs = next_costs
    return costs


def check():
    labels = ambient_labels()
    sites = []
    for omitted in range(SITES):
        bit = 1 << omitted
        covered_five = {index for mask, _, index in labels if not mask & bit}
        covered_four = {index for mask, _, index in labels if not mask & bit and mask.bit_count() <= 4}
        weights = minimum_weights(omitted)
        if covered_five != {index for index, cost in enumerate(weights) if cost <= 5}:
            raise ValueError(f"Independent weight-five coverage disagrees at site {omitted + 1}")
        if covered_four != {index for index, cost in enumerate(weights) if cost <= 4}:
            raise ValueError(f"Independent weight-four coverage disagrees at site {omitted + 1}")
        missing = set(range(CHARACTERS)) - covered_four
        rays = sorted(index for index in missing if index < negate(index))
        expected = {signed for index in rays for signed in (index, negate(index))}
        if len(covered_five) != CHARACTERS or len(rays) != 2 or missing != expected:
            raise ValueError(f"Coverage at site {omitted + 1} does not give two nonzero character pairs")
        sites.append({"omitted_site": omitted + 1, "characters_covered_through_weight_five": len(covered_five),
                      "characters_covered_through_weight_four": len(covered_four),
                      "missing_ray_representatives": [CHARACTER_VECTORS[index] for index in rays]})
    return {"character_count": CHARACTERS, "coverage_methods": ["low-weight enumeration", "minimum-weight dynamic programming"],
            "sites": sites}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    args = parser.parse_args()
    report = json.dumps(check(), indent=2, sort_keys=True) + "\n"
    if args.verify is not None:
        if json.loads(args.verify.read_text()) != json.loads(report):
            raise ValueError("The archived coverage report does not match the exact calculation")
    else:
        args.output.write_text(report)
    print(json.dumps({"omitted_sites": SITES, "characters_at_weight_five_per_site": CHARACTERS,
                      "characters_at_weight_four_per_site": CHARACTERS - 4, "missing_rays_per_site": 2}))


if __name__ == "__main__":
    main()
