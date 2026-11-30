"""Exact controls and an archive audit for the tripartition endpoint proof."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import comb, lcm
from pathlib import Path

import numpy as np

from three_copy_fine_budget import N, model
from three_copy_high_trivial import recover, violation_report
from three_copy_swap_compression import augment
from three_copy_tripartition_energy import incumbent_model


def latin_control():
    permutations3 = tuple(permutations(range(3)))
    count = 0
    for rows in product(permutations3, repeat=3):
        if not all(len(set(column)) == 3 for column in zip(*rows, strict=True)):
            continue
        slope_x = (rows[0][1] - rows[0][0]) % 3
        slope_y = (rows[1][0] - rows[0][0]) % 3
        if not slope_x or not slope_y:
            raise ValueError("A Latin coordinate has zero slope")
        if any(rows[y][x] != (rows[0][0] + slope_x*x + slope_y*y) % 3
               for x, y in product(range(3), repeat=2)):
            raise ValueError("A ternary Latin square is not affine")
        count += 1
    if count != 12:
        raise ValueError("Unexpected number of ternary Latin squares")
    return count


def multiply_eisenstein(a, b, c, d):
    """Matrix product over the integer basis 1, omega."""
    omega_squared = b @ d
    return a @ c - omega_squared, a @ d + b @ c - omega_squared


def index(word, sites):
    value = 0
    for i in sites:
        value = 3*value + word[i]
    return value


def ring_phases():
    return {x: sum(x[i]*x[(i+1) % 5] for i in range(5)) % 3 for x in product(range(3), repeat=5)}


def ring_channel_control(phases, one, target):
    """Check the normalized Gram idempotence on an ordered (1,2,2) split."""
    left = tuple(i for i in range(5) if i != one and i not in target)
    phase = np.zeros((9, 3, 9), dtype=np.int64)
    for word, exponent in phases.items():
        phase[index(word, left), word[one], index(word, target)] = exponent
    difference = (phase[:, :, :, None, None] - phase[:, None, None, :, :]) % 3
    real = np.asarray((1, 0, -1))[difference].sum(axis=0).transpose(1, 3, 0, 2).reshape(81, 9)
    imag = np.asarray((0, 1, -1))[difference].sum(axis=0).transpose(1, 3, 0, 2).reshape(81, 9)
    kr, ki = multiply_eisenstein((real-imag).T, -imag.T, real, imag)
    kr, ki = 27*kr, 27*ki
    denominator = 3**10
    square_r, square_i = multiply_eisenstein(kr, ki, kr, ki)
    if not np.array_equal(square_r, denominator*kr) or not np.array_equal(square_i, denominator*ki):
        raise ValueError("The small-state channel is not an exact conditional expectation")
    if np.trace(kr) != 3*denominator or np.trace(ki):
        raise ValueError("The small-state normalized channel Gram has the wrong rank")
    return Fraction(int(np.trace(square_r)), denominator**2 * 27**2)


def ring_control():
    phases = ring_phases()
    supports = Counter()
    for x in phases:
        z = tuple((x[(i-1) % 5]+x[(i+1) % 5]) % 3 for i in range(5))
        support = frozenset(i for i in range(5) if x[i] or z[i])
        supports[support] += 1
    if any(0 < len(support) < 3 for support in supports):
        raise ValueError("The five-cycle graph is not an AME control")
    shortenings = 0
    for k in range(3, 6):
        for sites in combinations(range(5), k):
            size = sum(count for support, count in supports.items() if support <= set(sites))
            if size != 3**(2*k-5):
                raise ValueError("The control has a wrong shortening rank")
            shortenings += 1
    count = 0
    for one in range(5):
        for target in combinations((i for i in range(5) if i != one), 2):
            energy = ring_channel_control(phases, one, target)
            if energy != Fraction(1, 3**5):
                raise ValueError("The five-cycle control does not saturate")
            count += 1
    return shortenings, count


def rank_induction():
    if (3**2-1)//2 >= 7 or (3**3-1)//2 < 7:
        raise ValueError("The projective-line count at length seven failed")
    ranks = {6: 1, 7: 3}
    for k in range(8, 12):
        ranks[k] = 2*ranks[k-1] - ranks[k-2]
    if any(rank != 2*k-11 for k, rank in ranks.items()):
        raise ValueError("The shortening ranks fail the marginal-rank caps")
    return ranks


def infer_archived_energy(witness, previous):
    saved = json.loads(previous.read_text())
    data = augment(model(witness))
    rows, column = incumbent_model(data)
    weights, values = recover(saved["certificate"], data, rows, column)
    if violation_report(rows, values)["total"]:
        raise ValueError("The archived basis does not satisfy its inherited count conditions")
    # Count labeled ten-site subsets directly rather than using the tripartition solver.
    common = lcm(*(mass.denominator for mass in weights.values()))
    tally = 0
    for count, mass in weights.items():
        word = (0,)*count[0] + (1,)*count[1]
        for subset in combinations(word, 10):
            antisymmetric = sum(subset)
            tally += int(mass*common) * 6**(10-antisymmetric) * 3**antisymmetric
    total = Fraction(2**10*tally, comb(N, 10)*common)
    inferred = (total-Fraction(12524, 19683))/252
    if str(inferred) != saved["inferred_energies"]["1,5,5"] or inferred != Fraction(1, 3**N):
        raise ValueError("The archived endpoint did not replay")
    return total, inferred


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("archive", type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    args = parser.parse_args()
    total, endpoint = infer_archived_energy(args.witness, args.archive)
    shortenings, channel_cuts = ring_control()
    result = {
        "witness_sha256": sha256(args.witness.read_bytes()).hexdigest(),
        "archived_law_sha256": sha256(args.archive.read_bytes()).hexdigest(),
        "archived_order_ten_energy": str(total),
        "archived_1_5_5_energy": str(endpoint),
        "ternary_latin_squares": latin_control(),
        "control_cycle_shortening_sets": shortenings,
        "control_cycle_saturated_channels": channel_cuts,
        "forced_shortening_dimensions": {str(k): rank for k, rank in rank_induction().items()},
        "status": "exact_controls_passed",
    }
    if args.verify:
        if result != json.loads(args.verify.read_text()):
            raise ValueError("The exact controls failed to replay")
    else:
        args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({**result, "verified": bool(args.verify)}, sort_keys=True))


if __name__ == "__main__":
    main()
