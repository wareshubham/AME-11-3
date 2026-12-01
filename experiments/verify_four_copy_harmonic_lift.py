"""Replay harmonic lift certificates without calls to the solver or its acceptance routines."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
import json
from pathlib import Path

from flint import fmpq, fmpq_mat

from four_copy_conditional_cauchy import cauchy_directions, cauchy_moment_bounds
from four_copy_conditional_moment import audit_conditional_moments, conditional_moment_bounds
from four_copy_harmonic import test_model
from four_copy_harmonic_lift import AggregateModel, FixedAggregateModel, first_model_round, master_terms, no_features
from four_copy_outer_fourth import audit_outer_fourth
from four_copy_pair_exchange import AntisymmetricReferenceModel, quotient, split_masses
from four_copy_paired_swaps import build_model, collapse
from four_copy_postselection import Row
from four_copy_projection_overlap import strengthen_projection_caps
from four_copy_reference_spectral import audit_reference, reference_bounds, strengthen_reference_bounds


def indexed(values, limit):
    if len(set(values)) != len(values) or any(type(i) is not int or not 0 <= i < limit for i in values):
        raise ValueError("Invalid certificate index list")
    return values


def dot(coefficients, values):
    return sum(coefficient * values.get(key, 0) for key, coefficient in coefficients.items())


def measure(masses, terms):
    values = defaultdict(Q)
    for count, weight in masses.items():
        for key, coefficient in terms(count):
            values[key] += coefficient * weight
    return values


def audit_model(model, masses):
    if sum(masses.values()) != 1 or any(weight < 0 for weight in masses.values()):
        raise ValueError("Invalid probability law")
    totals = [Q(0)] * len(model.targets)
    shapes = defaultdict(Q)
    for count, weight in masses.items():
        shapes[collapse(count, 0)] += weight
        for row, coefficient in model.equalities(count):
            totals[row] += weight * coefficient
    if totals != model.targets:
        raise ValueError("Replay violated a base equation")
    for count, cap in zip(model.cells, model.caps, strict=True):
        if masses.get(count, Q(0)) > cap * shapes[collapse(count, 0)]:
            raise ValueError("Replay violated an irrep projection bound")


def basis_masses(model, certificate, equalities, bounds, terms):
    support = indexed(certificate["support_indices"], len(model.cells))
    active = indexed(certificate["selected_active_bounds"], len(bounds))
    caps = indexed(certificate["cap_cells"], len(model.cells))
    if any(model.caps[i] >= 1 for i in caps):
        raise ValueError("Inactive projection bound named as a basis row")
    extras = equalities + [bounds[i] for i in active]
    targets = model.targets + [row.rhs for row in extras] + [Q(0)] * len(caps)
    rows = indexed(certificate["selected_rows"], len(targets))
    if not support or len(support) != len(rows):
        raise ValueError("Nonsquare replay basis")
    columns = []
    for i in support:
        count = model.cells[i]
        coefficients = dict(model.equalities(count))
        features = dict(terms(count))
        for row in rows:
            extra = row - len(model.targets)
            if 0 <= extra < len(extras):
                coefficients[row] = dot(extras[extra].coefficients, features)
            if extra >= len(extras):
                cap_cell = caps[extra-len(extras)]
                cap = model.caps[cap_cell]
                same_irrep = collapse(count, 0) == collapse(model.cells[cap_cell], 0)
                coefficients[row] = (cap.denominator if i == cap_cell else 0) - cap.numerator * same_irrep
        columns.append([coefficients.get(row, 0) for row in rows])
    matrix = fmpq_mat([[fmpq(value.numerator, value.denominator) for value in line]
                       for line in zip(*columns, strict=True)])
    rhs = fmpq_mat([[fmpq(targets[i].numerator, targets[i].denominator)] for i in rows])
    solution = matrix.solve(rhs)
    masses = {model.cells[i]: Q(int(solution[j, 0].p), int(solution[j, 0].q))
              for j, i in enumerate(support) if solution[j, 0]}
    audit_model(model, masses)
    return masses


def replay_basis(model, certificate, equalities, bounds, terms):
    masses = basis_masses(model, certificate, equalities, bounds, terms)
    features = measure(masses, terms)
    if any(dot(row.coefficients, features) != row.rhs for row in equalities):
        raise ValueError("Replay violated an additional equality")
    if any(dot(row.coefficients, features) > row.rhs for row in bounds):
        raise ValueError("Replay violated an additional inequality")
    return masses, features


def replay_dual(model, certificate, equalities, bounds, terms):
    y = [Q(value) for value in certificate["equalities"]]
    z = [Q(value) for value in certificate["bounds"]]
    caps = {int(i): Q(value) for i, value in certificate["caps"].items()}
    indexed(list(caps), len(model.cells))
    if len(y) != len(model.targets) + len(equalities) or len(z) != len(bounds):
        raise ValueError("Incorrect dual dimensions")
    if any(v < 0 for v in z) or any(v < 0 or model.caps[i] >= 1 for i, v in caps.items()):
        raise ValueError("Invalid dual sign or cap")
    cap_offset = defaultdict(Q)
    for i, multiplier in caps.items():
        cap_offset[collapse(model.cells[i], 0)] -= multiplier * model.caps[i].numerator
    coefficients = defaultdict(Q)
    rhs = sum(weight * target for weight, target in zip(y[:len(model.targets)], model.targets, strict=True))
    for row, multiplier in zip(equalities + bounds, y[len(model.targets):] + z, strict=True):
        rhs += row.rhs * multiplier
        if multiplier:
            for key, coefficient in row.coefficients.items():
                coefficients[key] += coefficient * multiplier
    minimum = None
    for i, count in enumerate(model.cells):
        column = (cap_offset[collapse(count, 0)] + caps.get(i, 0) * model.caps[i].denominator
                  + sum(y[j] * coefficient for j, coefficient in model.equalities(count))
                  + dot(coefficients, dict(terms(count))))
        minimum = column if minimum is None else min(minimum, column)
    if minimum < 0 or rhs >= 0:
        raise ValueError("Invalid Farkas combination")
    return y, rhs, minimum


def quadratic_bound(label, block, direction):
    if len(direction) != len(block) or not any(direction) or any(type(v) is not int for v in direction):
        raise ValueError("Invalid covariance direction")
    coefficients, rhs = defaultdict(Q), Q(0)
    for i, x in enumerate(direction):
        for j, y in enumerate(direction):
            if x and y:
                entry = block[i][j]
                rhs -= x * y * entry.rhs
                for key, coefficient in entry.coefficients.items():
                    coefficients[key] -= x * y * coefficient
    return Row("covariance_cut", (*label, *direction), dict(coefficients), rhs)


def positive_block(block, features):
    matrix = [[dot(row.coefficients, features) - row.rhs for row in line] for line in block]
    matrix = [[(matrix[i][j] + matrix[j][i]) / 2 for j in range(len(block))] for i in range(len(block))]
    while matrix:
        pivot = max(range(len(matrix)), key=lambda i: matrix[i][i])
        diagonal = matrix[pivot][pivot]
        if diagonal <= 0:
            return diagonal == 0 and not any(value for row in matrix for value in row)
        rest = [i for i in range(len(matrix)) if i != pivot]
        matrix = [[matrix[i][j] - matrix[i][pivot] * matrix[pivot][j] / diagonal for j in rest] for i in rest]
    return True


def verify(saved, sites=11, *, check_conditional_moments=False, active_haar=False, check_cauchy_moments=False,
           extra_bounds=(), check_outer_fourth=False):
    base = build_model(sites)
    if check_outer_fourth and sites != 11:
        raise ValueError("The outer fourth-moment audit requires eleven sites")
    expanded = AntisymmetricReferenceModel(base)
    detail = AntisymmetricReferenceModel(quotient(base))
    aggregate = AggregateModel(detail)
    if (saved["aggregate_columns"], saved["detailed_columns"]) != (len(aggregate.cells), len(detail.cells)):
        raise ValueError("Archived model dimensions differ")
    order = sites // 2
    equalities, base_bounds, block_list = test_model(
        sites, order, Q(1, 3**(sites-order)), pair_exchange=True, flat=True
    )
    blocks = dict(block_list)
    conditional = (tuple(conditional_moment_bounds(sites, order, Q(1, 3**(sites-order))))
                   if check_conditional_moments or active_haar else ())
    if active_haar:
        base_bounds += list(conditional)
    base_bounds += list(extra_bounds)
    cauchy = (tuple(cauchy_moment_bounds(sites, order, Q(1, 3**(sites-order))))
              if check_cauchy_moments else ())
    spectral = tuple(reference_bounds()) if sites == 11 else ()
    original_reference = {(row.family, row.label): row for row in base_bounds if row.family.startswith("flat_")}
    tightened = 0
    for row in spectral:
        original = original_reference["flat_" + row.family.rsplit("_", 1)[-1], row.label]
        if row.coefficients != original.coefficients or row.rhs > original.rhs:
            raise ValueError("Spectral bounds do not refine the original inequalities")
        tightened += row.rhs < original.rhs
    learned, rounds = [], []
    spectral_from = first_model_round(saved, "reference_spectral_from")
    projection_caps_from = first_model_round(saved, "projection_caps_from")
    status = "inconclusive"
    for iteration, record in enumerate(saved["rounds"], 1):
        if iteration == spectral_from:
            base_bounds = strengthen_reference_bounds(base_bounds)
        if iteration == projection_caps_from:
            detail, cap_stats = strengthen_projection_caps(detail)
            if cap_stats != saved["projection_caps"]:
                raise ValueError("Independent replay of projection caps differs")
        cut_list = [quadratic_bound(tuple(label), blocks[tuple(label)], direction)
                    for label, direction in record["cuts"]]
        bounds = base_bounds + cut_list + learned
        result = {"covariance_cuts": len(cut_list), "prior_lift_cuts": len(learned)}
        if iteration >= spectral_from:
            result["spectral_bounds_imposed"] = True
        if iteration >= projection_caps_from:
            result["projection_caps_imposed"] = True
        rounds.append(result)
        if "aggregate_dual" in record:
            _, target, minimum = replay_dual(aggregate, record["aggregate_dual"], equalities, bounds, master_terms)
            if target != Q(record["master_info"]["dual_target"]):
                raise ValueError("Aggregate dual target mismatch")
            result["aggregate_dual"] = {"target": str(target), "minimum_column": str(minimum)}
            status = "exact_infeasible"
            break
        if "aggregate_basis" not in record:
            if "master_recovery_error" in record:
                attempt = record["master_info"]["attempted_basis"]
                masses = basis_masses(aggregate, attempt, equalities, bounds, master_terms)
                features = measure(masses, master_terms)
                failed = []
                for rows, one_sided in ((equalities, False), (bounds, True)):
                    for row in rows:
                        difference = dot(row.coefficients, features) - row.rhs
                        if difference > 0 or (difference < 0 and not one_sided):
                            failed.append({"family": row.family, "label": row.label, "rhs": str(row.rhs),
                                           "lhs_minus_rhs": str(difference)})
                if not failed:
                    raise ValueError("Archived basis rejection did not replay")
                result["rejected_basis"] = {"support": len(masses), "violations": failed}
                if conditional:
                    result["supplementary_conditional_violations"] = audit_conditional_moments(conditional, features)
                if cauchy:
                    result["supplementary_cauchy_violations"] = audit_conditional_moments(cauchy, features)
                    result["supplementary_cauchy_directions"] = cauchy_directions(
                        sites, order, Q(1, 3**(sites-order)), features
                    )
            continue
        masses, features = replay_basis(aggregate, record["aggregate_basis"], equalities, bounds, master_terms)
        failed = [list(label) for label, block in blocks.items() if not positive_block(block, features)]
        if record["block_audit"] != {"linear": {}, "covariance": failed}:
            raise ValueError("Independent PSD audit disagrees")
        result["aggregate"] = {"support": len(masses), "failed_blocks": failed}
        if check_outer_fourth:
            result["outer_fourth"] = audit_outer_fourth(masses)
        if spectral:
            result["supplementary_spectral_violations"] = audit_reference(features, spectral)
        if conditional:
            result["supplementary_conditional_violations"] = audit_conditional_moments(conditional, features)
        if cauchy:
            result["supplementary_cauchy_violations"] = audit_conditional_moments(cauchy, features)
            result["supplementary_cauchy_directions"] = cauchy_directions(
                sites, order, Q(1, 3**(sites-order)), features
            )
        if status in ("inconclusive", "exact_aggregate_linear_feasible"):
            status = "exact_aggregate_linear_feasible" if failed else "exact_aggregate_feasible"
        lift = FixedAggregateModel(detail, aggregate, masses)
        if "lift_dual" in record:
            y, target, minimum = replay_dual(lift, record["lift_dual"], [], [], no_features)
            if target != Q(record["lift_info"]["dual_target"]):
                raise ValueError("Detailed lift dual target mismatch")
            rhs = sum(y[i] * value for i, value in enumerate(detail.targets))
            coeffs = {("aggregate_mass", group): -y[index] for group, index in lift.rows.items() if y[index]}
            if dot(coeffs, features) - rhs != -target:
                raise ValueError("Lift inequality does not reject the candidate by the certified amount")
            learned.append(Row("detailed_lift", (iteration,), coeffs, rhs))
            result["lift_dual"] = {"target": str(target), "minimum_column": str(minimum),
                                   "checked_columns": len(detail.cells), "nonzero_aggregate_coefficients": len(coeffs)}
        if "detailed_basis" in record:
            detail_masses, _ = replay_basis(lift, record["detailed_basis"], [], [], no_features)
            audit_model(expanded, split_masses(detail_masses))
            result["detailed"] = {"quotient_support": len(detail_masses),
                                  "expanded_reference_rows": len(expanded.labels)}
            status = "exact_joint_linear_feasible" if failed else "exact_joint_feasible"
    if status != saved["status"] or (status == "inconclusive" and not active_haar):
        raise ValueError(f"Independently replayed status differs: {status}")
    checked = {"verified": status, "aggregate_columns": len(aggregate.cells), "detailed_columns": len(detail.cells),
            "covariance_blocks": len(blocks), "supplementary_spectral_bounds": len(spectral),
            "strictly_tightened_spectral_bounds": tightened, "rounds": rounds}
    if active_haar:
        checked["active_haar_bounds"] = len(conditional)
    if extra_bounds:
        checked["additional_active_bounds"] = len(extra_bounds)
    if cauchy:
        checked["supplementary_cauchy_bounds"] = len(cauchy)
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("result", type=Path)
    parser.add_argument("--conditional-moments", action="store_true")
    parser.add_argument("--active-haar", action="store_true",
                        help="include the conditional Haar inequalities in all archived solve rows")
    parser.add_argument("--cauchy-moments", action="store_true",
                        help="also audit the tighter successive Haar increments")
    parser.add_argument("--outer-fourth", action="store_true",
                        help="also evaluate the exact balanced fourth-moment bounds")
    args = parser.parse_args()
    print(json.dumps(verify(json.loads(args.result.read_text()),
                            check_conditional_moments=args.conditional_moments,
                            active_haar=args.active_haar,
                            check_cauchy_moments=args.cauchy_moments,
                            check_outer_fourth=args.outer_fourth), indent=2))
