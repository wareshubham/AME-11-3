"""Check exact constants and the ternary parity step of the Fourier-gap proof."""

import argparse
from fractions import Fraction as F
from itertools import permutations, product
import json
from math import comb
from pathlib import Path


def constants():
    gap = F(2, 10**16)
    count = 6*comb(11, 6)
    total = count * 3**12 * gap
    sum_t = 2*total/(1-total)
    energy_norm = F(1, 1250)
    local_error = F(1, 290)
    stabilizer_error = F(2, 5)
    fixed_probability = 1 - 11*stabilizer_error**2/3
    comparisons = [
        count == 2772,
        total < F(1, 2),
        81*sum_t < F(1, 2),
        sum_t < energy_norm**2,
        2 < F(10, 7)**2,
        1 - 4*energy_norm**2 > 0,
        3 * (2*F(10, 7)*energy_norm)**2 < F(1, 4),
        F(32, 15) < F(3, 2)**2,
        3*F(10, 7)*energy_norm < local_error,
        82 < F(91, 10)**2,
        F(82, 3)*local_error**2 < 1,
        F(91, 10) + F(82, 3)*local_error < F(19, 2),
        (2*local_error)**2 < 3,
        (19*local_error)**2 < 3,
        energy_norm + 114*local_error < stabilizer_error,
        (4*stabilizer_error)**2 < 3,
        fixed_probability > F(1, 3),
        3*fixed_probability > stabilizer_error**2,
        gap < F(1, 181398528),
    ]
    if not all(comparisons):
        raise ValueError("A rational proof comparison failed")
    return {
        "average_energy_gap": str(gap), "tripartition_count": count,
        "total_gram_deficit_cap": str(total), "dephasing_loss_sum_cap": str(sum_t),
        "stabilization_norm_sum_cap": str(energy_norm), "local_projective_error_cap": str(local_error),
        "rounded_stabilizer_error_cap": str(stabilizer_error),
        "fixed_space_probability_floor": str(fixed_probability),
        "commutator_average_square_gap": str(2*3**9*gap), "comparisons": len(comparisons),
    }


def affine_ternary_squares():
    permutations_of_symbols = list(permutations(range(3)))
    latin = {rows for rows in product(permutations_of_symbols, repeat=3)
             if all(len(set(column)) == 3 for column in zip(*rows, strict=True))}
    affine = {tuple(tuple((a*x+b*y+c) % 3 for y in range(3)) for x in range(3))
              for a, b, c in product((1, 2), (1, 2), range(3))}
    if latin != affine or len(latin) != 12:
        raise ValueError("The ternary two-variable slice statement failed")
    return len(latin)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = json.dumps({"constants": constants(), "affine_ternary_latin_squares": affine_ternary_squares(),
                       "verified": True}, sort_keys=True) + "\n"
    args.output.write_text(data)
    print(data, end="")
