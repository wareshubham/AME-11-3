"""Replay the outer-minimum certificates using the raw feature coordinates."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
import json
from pathlib import Path

from four_copy_outer_fourth import OUTER_FOURTH, OUTER_FOURTH_DENOMINATOR
from four_copy_outer_minimum import PHYSICAL_UPPER, exact_columns, fingerprint, frozen_problem
from verify_four_copy_harmonic_lift import dot, positive_block, replay_basis, replay_dual
from four_copy_harmonic_lift import master_terms


def verify(report):
    model, _, equalities, bounds, blocks, objective = frozen_problem()
    columns, caps = exact_columns(model, equalities, bounds)
    expected = fingerprint(model, equalities, bounds, columns, objective)
    if report["model_sha256"] != expected:
        raise ValueError("The exact model fingerprint differs")
    if Q(report["physical_upper"]) != PHYSICAL_UPPER:
        raise ValueError("The comparison threshold differs")
    audit = {"model_sha256": expected, "physical_upper": str(PHYSICAL_UPPER)}
    if "dual" in report:
        y = list(map(Q, report["dual"]["equalities"]))
        z = list(map(Q, report["dual"]["inequalities"]))
        if len(y) != len(model.targets) + len(equalities) or len(z) != len(bounds) + len(caps):
            raise ValueError("Invalid multiplier count")
        if any(weight < 0 for weight in z):
            raise ValueError("Negative inequality multiplier")
        feature_weights = defaultdict(Q)
        constant = sum(weight * target for weight, target in zip(y[:len(model.targets)], model.targets, strict=True))
        for weight, row in zip(y[len(model.targets):] + [-v for v in z[:len(bounds)]],
                               equalities + bounds, strict=True):
            if weight:
                constant += weight * row.rhs
                for feature, coefficient in row.coefficients.items():
                    feature_weights[feature] += weight * coefficient
        cap_column = defaultdict(Q)
        for i, weight in zip(caps, z[len(bounds):], strict=True):
            if weight:
                for j, coefficient in model.cap_row(i):
                    cap_column[j] += weight * coefficient
        # The all-ones normalization follows from the one-hot shape rows.
        shape_rows = set(model.shapes.values())
        if sum(model.targets[i] for i in shape_rows) != 1:
            raise ValueError("The normalization target differs from one")
        residuals = []
        for j, cell in enumerate(model.cells):
            column = list(model.equalities(cell))
            if sum(value for i, value in column if i in shape_rows) != 1:
                raise ValueError("The shape rows do not normalize this column")
            features = dict(master_terms(cell))
            cost = Q(243**2, OUTER_FOURTH_DENOMINATOR) * features.get(OUTER_FOURTH, 0)
            if objective[j] != cost:
                raise ValueError("The objective differs in raw feature coordinates")
            residuals.append(cost - sum(y[i] * value for i, value in column)
                             - dot(feature_weights, features) + cap_column[j])
        residual = min(residuals)
        lower = constant + residual
        if lower != Q(report["lower_bound"]) or residual != Q(report["minimum_residual"]):
            raise ValueError("Lower-bound certificate does not replay")
        audit.update(lower_bound=str(lower), lower_at_least_physical_upper=lower >= PHYSICAL_UPPER,
                     checked_dual_columns=len(residuals), minimum_residual=str(residual))
    if "primal_basis" in report:
        masses, features = replay_basis(model, report["primal_basis"], equalities, bounds, master_terms)
        upper = Q(243**2, OUTER_FOURTH_DENOMINATOR) * features[OUTER_FOURTH]
        failures = [list(label) for label, block in blocks if not positive_block(block, features)]
        if (upper != Q(report["upper_bound"]) or report["block_audit"] != {"linear": {}, "covariance": failures}):
            raise ValueError("Primal certificate does not replay")
        if "lower_bound" in audit and Q(audit["lower_bound"]) > upper:
            raise ValueError("Certified lower bound exceeds feasible objective")
        audit.update(upper_bound=str(upper), upper_below_physical_upper=upper < PHYSICAL_UPPER,
                     primal_support=len(masses), failed_covariance_blocks=len(failures))
    if "farkas" in report:
        _, target, minimum = replay_dual(model, report["farkas"], equalities, bounds, master_terms)
        if target != Q(report["farkas_target"]):
            raise ValueError("Farkas target does not replay")
        audit.update(farkas_target=str(target), minimum_farkas_column=str(minimum))
    if not any(key in audit for key in ("lower_bound", "upper_bound", "farkas_target")):
        raise ValueError("No exact certificate in the report")
    return audit


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("result", type=Path)
    print(json.dumps(verify(json.loads(parser.parse_args().result.read_text())), indent=2))
