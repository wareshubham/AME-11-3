"""Check the rational constants in the quantitative endpoint-density proof."""

import argparse
from fractions import Fraction as F
import json
from pathlib import Path


def certificate():
    fidelity = F(274, 275)
    rounding = 685
    # 1 - 3 xi^2 is the fidelity floor for nine rounded generators.
    xi_squared = (1-fidelity)/3
    epsilon_squared = xi_squared/rounding**2
    eta = epsilon_squared/(12+epsilon_squared)
    loss = 810*eta/(1-eta)
    checks = [
        loss < F(1, 1000),
        4*loss**2 <= F(1, 2),
        104*loss**2 < F(3, 4),
        53*loss**2 < F(3, 4),
        6+40*loss <= 7,
        (98*loss)**2+loss**2 < 1,
        5*81*7203*loss <= 1,
        8*epsilon_squared < 1,
        48*epsilon_squared < F(1, 4),
        36*epsilon_squared < F(1, 290)**2,
        1-3*rounding**2*epsilon_squared == fidelity,
        16*xi_squared < 3,
        1-11*xi_squared/3 > F(1, 3),
        3*(1-11*xi_squared/3) > xi_squared,
    ]
    if not all(checks):
        raise ValueError("A rational density comparison failed")
    return {
        "verified": True,
        "rank_nine_fidelity_cap": str(fidelity),
        "gram_deficit_threshold": str(eta),
        "projector_commutator_square_threshold": str(2*eta/27),
        "labeled_fourier_deficit_threshold": str(eta/3**12),
        "five_site_dephasing_loss_cap": str(loss),
        "rational_comparisons": len(checks),
        "minimum_pairs_above_threshold": 303,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    report = json.dumps(certificate(), sort_keys=True) + "\n"
    args.output.write_text(report)
    print(report, end="")
