"""Find and independently replay an aggregate law strictly below the physical upper bound."""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

from four_copy_harmonic_lift import FixedAggregateModel, audit_master, master_terms, no_features
from four_copy_outer_minimum import PHYSICAL_UPPER, frozen_problem
from four_copy_postselection import exact_equation_basis, find_law
from verify_four_copy_harmonic_lift import positive_block, replay_basis, replay_dual


def instance(ceiling):
    model, detail, equalities, bounds, blocks, objective = frozen_problem()
    # The upper row coefficients already give the physical objective.
    outer = next(row for row in bounds if row.family == "balanced_outer_fourth_upper")
    interior = outer._replace(family="outer_test_ceiling", rhs=ceiling)
    return model, detail, equalities, bounds + [interior], blocks, objective


def exact_score(model, masses, objective):
    return sum(masses.get(cell, 0) * c for cell, c in zip(model.cells, objective, strict=True))


def solve(output, method, ceiling):
    if not Q(1, 6) <= ceiling < PHYSICAL_UPPER:
        raise ValueError("The test ceiling must be in the allowed interval")
    model, detail, equalities, bounds, blocks, objective = instance(ceiling)
    selected = exact_equation_basis(model, equalities, master_terms)
    basis, masses, fit = find_law(model, equalities, bounds, 300, method=method, terms=master_terms,
                                  tolerance=1e-9, equality_rows=selected)
    report = {"solver": fit, "method": method, "imposed_aggregate_upper": str(ceiling)}
    if masses is not None:
        masses, audit = audit_master(model, basis, equalities, bounds, blocks)
        score = exact_score(model, masses, objective)
        report.update(basis=basis, exact_objective=str(score), below_physical_upper=score < PHYSICAL_UPPER,
                      covariance_failures=audit["covariance"])
        report["solver"].pop("attempted_basis", None)
        output.write_text(json.dumps(report, indent=2) + "\n")
        lift = FixedAggregateModel(detail, model, masses)
        certificate, weights, info = find_law(lift, [], [], 125, method=method, terms=no_features,
                                              tolerance=1e-9)
        report["lift"] = info
        if weights is not None:
            report["lift_basis"] = certificate
            report["lift"].pop("attempted_basis", None)
        if "dual_target" in info:
            report["lift_dual"] = certificate
    elif "dual_target" in fit:
        report["aggregate_dual"] = basis
    output.write_text(json.dumps(report, indent=2) + "\n")


def verify(report):
    model, detail, equalities, bounds, blocks, objective = instance(Q(report["imposed_aggregate_upper"]))
    if "aggregate_dual" in report:
        _, target, minimum = replay_dual(model, report["aggregate_dual"], equalities, bounds, master_terms)
        if target != Q(report["solver"]["dual_target"]):
            raise ValueError("Aggregate separator target differs")
        return {"aggregate_farkas_target": str(target), "minimum_column": str(minimum)}
    masses, features = replay_basis(model, report["basis"], equalities, bounds, master_terms)
    score = exact_score(model, masses, objective)
    failed = [list(label) for label, block in blocks if not positive_block(block, features)]
    if (score != Q(report["exact_objective"]) or not score < PHYSICAL_UPPER
            or report["covariance_failures"] != failed):
        raise ValueError("Aggregate witness did not replay")
    lower, = (row for row in bounds if row.family == "balanced_outer_fourth_lower")
    for cell, cost in zip(model.cells, objective, strict=True):
        if sum(lower.coefficients.get(key, 0) * value for key, value in master_terms(cell)) != -cost:
            raise ValueError("The exact lower row does not match the objective")
    exact_lower = -lower.rhs
    result = {"exact_lower_bound": str(exact_lower), "exact_upper_bound": str(score),
              "exact_minimum": str(score) if exact_lower == score else None,
              "physical_upper": str(PHYSICAL_UPPER), "lower_bound_columns_checked": len(model.cells),
              "primal_columns": len(masses), "failed_covariance_blocks": len(failed)}
    lift = FixedAggregateModel(detail, model, masses)
    if "lift_dual" in report:
        _, target, minimum = replay_dual(lift, report["lift_dual"], [], [], no_features)
        if target != Q(report["lift"]["dual_target"]):
            raise ValueError("Lift separator target differs")
        result.update(lift_farkas_target=str(target), minimum_lift_column=str(minimum),
                      lift_columns_checked=len(detail.cells))
    if "lift_basis" in report:
        weights, _ = replay_basis(lift, report["lift_basis"], [], [], no_features)
        result["lift_feasible_support"] = len(weights)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--method", choices=("highs-ds", "highs-ipm"), default="highs-ds")
    parser.add_argument("--ceiling", type=Q, default=Q(1, 4))
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify(json.loads(args.verify.read_text())), indent=2))
    else:
        solve(args.output, args.method, args.ceiling)
