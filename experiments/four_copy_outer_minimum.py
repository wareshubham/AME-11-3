"""Minimize the outer fourth moment over the archived aggregate relaxation."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

from four_copy_conditional_moment import conditional_moment_bounds
from four_copy_harmonic_lift import (
    AggregateModel, FixedAggregateModel, audit_master, lift_cut, master_terms, no_features,
)
from four_copy_harmonic import test_model
from four_copy_outer_fourth import outer_fourth_aggregate_bounds, outer_fourth_aggregate_cell
from four_copy_pair_exchange import AntisymmetricReferenceModel, quotient
from four_copy_paired_swaps import build_model
from four_copy_postselection import exact_dual, exact_equation_basis, make_bounds, scaled_matrices
from four_copy_projection_overlap import strengthen_projection_caps
from four_copy_reference_spectral import strengthen_reference_bounds

HAAR = Path("handovers/four-copy-haar-search")
sys.path.insert(0, str(HAAR))
from coupling import additional_rows
from verify_coupled import reconstructed_rows
from verify_four_copy_harmonic_lift import quadratic_bound, replay_basis, replay_dual

ARCHIVE = Path("experiments/four-copy-outer-fourth-retry-2026-12-01/result.json")
PRIOR = Path("experiments/four-copy-haar-active-2026-12-01/independent-verification.json")
EDGE_DEFICIT = Q(303, 1386 * 9 * 4645327501)
PHYSICAL_UPPER = Q(1, 3) - EDGE_DEFICIT


def frozen_problem():
    report = json.loads(ARCHIVE.read_text())
    base = build_model(11)
    detailed = AntisymmetricReferenceModel(quotient(base))
    aggregate = AggregateModel(detailed)
    detailed, caps = strengthen_projection_caps(detailed)
    if caps != report["projection_caps"] or len(aggregate.cells) != 753:
        raise ValueError("Frozen column or cap mismatch")
    equalities, bounds, blocks = test_model(11, 5, Q(1, 729), pair_exchange=True, flat=True)
    haar = [*conditional_moment_bounds(11, 5, Q(1, 729)), *additional_rows()]
    if haar[12:] != reconstructed_rows(json.loads(PRIOR.read_text()))[0] or len(haar) != 27:
        raise ValueError("Coupled Haar rows disagree")
    bounds = strengthen_reference_bounds([*bounds, *haar, *outer_fourth_aggregate_bounds()])
    objective = [243**2 * outer_fourth_aggregate_cell(cell) for cell in aggregate.cells]
    blocks_by_key = dict(blocks)
    learned = []
    for iteration, record in enumerate(report["rounds"], 1):
        active = make_bounds(bounds, blocks, record["cuts"])
        if active != bounds + [quadratic_bound(tuple(label), blocks_by_key[tuple(label)], direction)
                               for label, direction in record["cuts"]]:
            raise ValueError("Archived covariance rows disagree")
        masses, _ = replay_basis(aggregate, record["aggregate_basis"], equalities, active + learned, master_terms)
        if sum(masses.get(cell, 0) * c for cell, c in zip(aggregate.cells, objective, strict=True)) != Q(1, 3):
            raise ValueError("Archived objective does not evaluate to one third")
        lift = FixedAggregateModel(detailed, aggregate, masses)
        dual = record["lift_dual"]
        _, target, _ = replay_dual(lift, dual, [], [], no_features)
        cut, producer_target = lift_cut(lift, dual, iteration)
        if target != Q(producer_target) or target != Q(record["lift_info"]["dual_target"]):
            raise ValueError("Archived lift target differs")
        learned.append(cut)
    if len(learned) != 3:
        raise ValueError("Expected three archived lift cuts")
    return aggregate, detailed, equalities, active + learned, blocks, objective


def exact_columns(model, equalities, bounds):
    row_index = defaultdict(list)
    for i, row in enumerate(equalities + bounds, start=len(model.targets)):
        for feature, coefficient in row.coefficients.items():
            if coefficient:
                row_index[feature].append((i, coefficient))
    cap_cells = [i for i, cap in enumerate(model.caps) if cap < 1]
    columns = [defaultdict(Q, model.equalities(cell)) for cell in model.cells]
    for j, cell in enumerate(model.cells):
        for feature, value in master_terms(cell):
            if value:
                for i, coefficient in row_index.get(feature, ()):
                    columns[j][i] += value * coefficient
    for i, cap in enumerate(cap_cells, start=len(model.targets) + len(equalities) + len(bounds)):
        for j, coefficient in model.cap_row(cap):
            columns[j][i] += coefficient
    return [{i: value for i, value in col.items() if value} for col in columns], cap_cells


def fingerprint(model, equalities, bounds, columns, objective):
    digest = hashlib.sha256()
    for part in (model.cells, model.targets, equalities, bounds, model.caps, columns, objective):
        digest.update(repr(part).encode("ascii"))
        digest.update(b"\n")
    return digest.hexdigest()


def targets_for(model, equalities, bounds, cap_cells):
    return [*model.targets, *(row.rhs for row in equalities + bounds), *([Q(0)] * len(cap_cells))]


def bound_from_columns(columns, objective, targets, equality_count, y, z):
    if len(y) != equality_count or len(y) + len(z) != len(targets) or any(v < 0 for v in z):
        raise ValueError("Invalid multipliers")
    multipliers = [*y, *(-v for v in z)]
    constant = sum(c * b for c, b in zip(multipliers, targets, strict=True))
    reduced = [value - sum(coef * multipliers[i] for i, coef in col.items() if multipliers[i])
               for col, value in zip(columns, objective, strict=True)]
    return constant + min(reduced), min(reduced)


def basis_from_fit(fit, eq, ub, cap_cells, tolerance):
    import numpy as np
    from scipy.linalg import qr
    from scipy.sparse import vstack

    support = np.flatnonzero(fit.x > tolerance)
    active = np.flatnonzero(abs(fit.ineqlin.residual) < 1e-8)
    candidates = vstack((eq, ub[active]))[:, support].tocsr()
    nonzero = np.flatnonzero(candidates.getnnz(axis=1))
    if not len(support) or len(nonzero) < len(support):
        raise ValueError("Too few nonzero rows to recover a primal basis")
    _, _, pivots = qr(candidates[nonzero].toarray().T, mode="economic", pivoting=True)
    rows = nonzero[pivots[:len(support)]].tolist()
    active_rows = [int(active[i - eq.shape[0]]) for i in rows if i >= eq.shape[0]]
    caps = [cap_cells[i] for i in active_rows if i < len(cap_cells)]
    bounds = [i - len(cap_cells) for i in active_rows if i >= len(cap_cells)]
    positions = {i: eq.shape[0] + j for j, i in enumerate(
        [i for i in active_rows if i >= len(cap_cells)] + [i for i in active_rows if i < len(cap_cells)]
    )}
    return {"support_indices": support.tolist(), "selected_active_bounds": bounds, "cap_cells": caps,
            "selected_rows": [i if i < eq.shape[0] else positions[int(active[i - eq.shape[0]])] for i in rows]}


def exact_active_multipliers(columns, objective, basis, equality_count, bounds_count, cap_cells):
    from flint import fmpq, fmpq_mat

    extra = [*(equality_count + i for i in basis["selected_active_bounds"]),
             *(equality_count + bounds_count + cap_cells.index(i) for i in basis["cap_cells"])]
    rows = [i if i < equality_count else extra[i - equality_count] for i in basis["selected_rows"]]
    support = basis["support_indices"]

    def convert(value):
        return fmpq(value.numerator, value.denominator)

    matrix = fmpq_mat([[convert(columns[j].get(i, 0)) for i in rows] for j in support])
    rhs = fmpq_mat([[convert(objective[j])] for j in support])
    solution = matrix.solve(rhs)
    all_weights = [Q(0)] * (equality_count + bounds_count + len(cap_cells))
    for k, i in enumerate(rows):
        value = solution[k, 0]
        all_weights[i] = Q(int(value.p), int(value.q))
    return all_weights[:equality_count], [-v for v in all_weights[equality_count:]]


def solve(output, method, seconds):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import hstack

    model, _, equalities, bounds, blocks, objective = frozen_problem()
    columns, cap_cells = exact_columns(model, equalities, bounds)
    eq, ub, b_eq, b_ub, caps, eq_scale, ub_scale = scaled_matrices(model, equalities, bounds, terms=master_terms)
    if caps != cap_cells:
        raise ValueError("Numerical cap ordering differs")
    equality_count = len(b_eq)
    targets = targets_for(model, equalities, bounds, cap_cells)
    keep = exact_equation_basis(model, equalities, master_terms)
    upper, = (i + len(caps) for i, row in enumerate(bounds) if row.family == "balanced_outer_fourth_upper")
    cost = ub[upper:upper + 1].toarray().ravel() / ub_scale[upper]
    # The physical objective is of order one, but the scaled probabilities
    # are often very small. Scaling the objective is undone in the dual.
    objective_scale = 1 / max(abs(cost))
    options = {"time_limit": seconds, "small_matrix_value": 1e-12, "threads": 1, "disp": True,
               "primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9}
    fit = linprog(cost * objective_scale, A_eq=eq[keep], b_eq=b_eq[keep], A_ub=ub, b_ub=b_ub,
                  bounds=(0, None), method=method, options=options)
    report = {"method": method, "solver_status": int(fit.status), "solver_message": fit.message,
              "physical_upper": str(PHYSICAL_UPPER), "columns": len(model.cells),
              "equalities": equality_count, "inequalities": len(b_ub), "equality_rank": len(keep),
              "model_sha256": fingerprint(model, equalities, bounds, columns, objective)}
    if fit.success:
        report["numerical_objective"] = float(fit.fun / objective_scale)
        y = [Q(0)] * equality_count
        for i, weight in zip(keep, fit.eqlin.marginals, strict=True):
            y[i] = Q(float(weight * eq_scale[i] / objective_scale)).limit_denominator(10**12)
        z_numeric = [Q(max(0.0, float(-v * scale / objective_scale))).limit_denominator(10**12)
                     for v, scale in zip(fit.ineqlin.marginals, ub_scale, strict=True)]
        z = z_numeric[len(caps):] + z_numeric[:len(caps)]
        lower, residual = bound_from_columns(columns, objective, targets, equality_count, y, z)
        report["dual_source"] = "rounded_marginals"
        report["primal_recovery_errors"] = []
        for threshold in (0, 1e-12, 1e-10):
            try:
                basis = basis_from_fit(fit, eq, ub, caps, threshold)
                masses, check = audit_master(model, basis, equalities, bounds, blocks)
                if lower < PHYSICAL_UPPER:
                    try:
                        exact_y, exact_z = exact_active_multipliers(
                            columns, objective, basis, equality_count, len(bounds), caps)
                        exact_lower, exact_residual = bound_from_columns(
                            columns, objective, targets, equality_count, exact_y, exact_z)
                        if exact_lower > lower:
                            y, z, lower, residual = exact_y, exact_z, exact_lower, exact_residual
                            report["dual_source"] = "exact_active_basis"
                    except (ValueError, ZeroDivisionError) as error:
                        report["dual_basis_error"] = str(error)
                upper_bound = sum(masses.get(cell, 0) * c for cell, c in zip(model.cells, objective, strict=True))
                report.update(primal_basis=basis, upper_bound=str(upper_bound), block_audit=check)
                break
            except (ValueError, ZeroDivisionError) as error:
                report["primal_recovery_errors"].append(str(error))
        report.update(lower_bound=str(lower), minimum_residual=str(residual),
                      dual={"equalities": list(map(str, y)), "inequalities": list(map(str, z))})
    elif fit.status == 2:
        dual = linprog(np.r_[b_eq[keep], b_ub], A_ub=-hstack((eq[keep].T, ub.T)),
                       b_ub=np.zeros(len(model.cells)), bounds=[(-1, 1)] * len(keep) + [(0, 1)] * len(b_ub),
                       method=method, options=options)
        report["farkas_search_status"] = int(dual.status)
        if dual.success:
            y = [Q(0)] * equality_count
            for i, weight in zip(keep, dual.x[:len(keep)], strict=True):
                y[i] = Q(float(weight * eq_scale[i])).limit_denominator(10**14)
            z = [Q(max(0.0, float(v * scale))).limit_denominator(10**14)
                 for v, scale in zip(dual.x[len(keep):], ub_scale, strict=True)]
            certificate = {"equalities": list(map(str, y)), "bounds": list(map(str, z[len(caps):])),
                           "caps": {str(i): str(v) for i, v in zip(caps, z[:len(caps)], strict=True) if v}}
            try:
                report["farkas_target"] = exact_dual(model, equalities, bounds, certificate,
                                                    repair=True, terms=master_terms)
                report["farkas"] = certificate
            except ValueError as error:
                report["farkas_recovery_error"] = str(error)
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: value for key, value in report.items()
                      if key not in {"dual", "primal_basis", "farkas", "block_audit"}}), flush=True)


def control():
    columns = [{0: Q(1)}, {0: Q(1), 1: Q(1)}]
    assert bound_from_columns(columns, [Q(1), Q(2)], [Q(1), Q(1)], 1, [Q(1)], [Q(0)]) == (1, 0)
    try:
        bound_from_columns(columns, [Q(1), Q(2)], [Q(1), Q(1)], 1, [Q(1)], [Q(-1)])
    except ValueError:
        return
    raise AssertionError("Invalid multiplier sign was accepted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--method", choices=("highs-ds", "highs-ipm"), default="highs-ds")
    parser.add_argument("--seconds", type=int, default=300)
    args = parser.parse_args()
    control()
    if args.output:
        solve(args.output, args.method, args.seconds)


if __name__ == "__main__":
    main()
