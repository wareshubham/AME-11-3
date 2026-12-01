"""Use exact lift cuts to couple harmonic masses to the detailed swap law."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
import json
from math import comb, prod
from pathlib import Path

from four_copy_harmonic import (
    add_cuts, aggregate_class, audit, initial_cuts, make_bounds, old_law, orbit_terms, save, test_model,
)
from four_copy_outer_fourth import OUTER_FOURTH, OUTER_FOURTH_DENOMINATOR, outer_fourth_aggregate_cell
from four_copy_pair_exchange import (
    AntisymmetricReferenceModel, SIGN_EXCHANGE, collect_masses, quotient, representative, split_masses,
)
from four_copy_paired_swaps import Model, build_model, collapse, multinomial, verify_weights
from four_copy_postselection import Row, evaluate, exact_dual, exact_equation_basis, features, find_law, recover, controls
from four_copy_projection_overlap import strengthen_projection_caps
from four_copy_reference_spectral import strengthen_reference_bounds
from three_copy_fine_budget import compositions, subcounts


COARSE_EXCHANGE = (0, 1, 2, 4, 3, 5)
COARSE_RANKS = (15, 15, 6, 18, 18, 9)


class AggregateModel(Model):
    def __init__(self, detail):
        labels = {}
        for count in detail.cells:
            labels.setdefault(aggregate_class(count, True), count)
        cells = list(labels.values())
        sites = sum(cells[0])
        targets = detail.targets[:len(detail.shapes)]
        moments = {}
        for count in compositions(detail.order, 6):
            key = representative(count, COARSE_EXCHANGE)
            if count != key:
                continue
            size = 1 if count[3] == count[4] else 2
            moments[key] = len(targets)
            weight = prod(rank**power for rank, power in zip(COARSE_RANKS, count, strict=True))
            targets.append(Q(size * comb(sites, detail.order) * multinomial(count) * weight,
                             81**detail.order))
        super().__init__(detail.order, cells, detail.shapes, moments, targets,
                         [Q(1)] * len(cells), {})
        self.labels = labels

    def equalities(self, count):
        shape = collapse(count, 1)
        yield self.shapes[representative(shape, SIGN_EXCHANGE)], 1
        coarse = (count[0], count[1], count[4], *shape[1:])
        totals = Counter()
        for sample, value in subcounts(coarse, self.order):
            totals[self.moments[representative(sample, COARSE_EXCHANGE)]] += value
        yield from totals.items()

    def project(self, detail_weights):
        masses = defaultdict(Q)
        for count, value in detail_weights.items():
            masses[self.labels[aggregate_class(count, True)]] += value
        return masses


class FixedAggregateModel(Model):
    def __init__(self, detail, aggregate, masses):
        targets = [*detail.targets, *(masses.get(count, Q(0)) for count in aggregate.cells)]
        super().__init__(detail.order, detail.cells, detail.shapes, detail.moments, targets,
                         detail.caps, detail.groups)
        self.detail = detail
        self.rows = {key: len(detail.targets) + i for i, key in enumerate(aggregate.labels)}

    def equalities(self, count):
        yield from self.detail.equalities(count)
        yield self.rows[aggregate_class(count, True)], 1


def master_terms(count):
    yield from orbit_terms(count)
    yield ("aggregate_mass", aggregate_class(count, True)), 1
    if sum(count) == 11:
        coefficient = OUTER_FOURTH_DENOMINATOR * outer_fourth_aggregate_cell(count)
        if coefficient.denominator != 1:
            raise ValueError("The aggregate fourth-moment coefficient did not clear to an integer")
        yield OUTER_FOURTH, coefficient.numerator


def no_features(_count):
    return ()


def lift_cut(lift, certificate, iteration):
    value = exact_dual(lift, [], [], certificate, terms=no_features)
    multipliers = [Q(value) for value in certificate["equalities"]]
    constants = zip(multipliers[:len(lift.detail.targets)], lift.detail.targets, strict=True)
    row = Row("detailed_lift", (iteration,), {
        ("aggregate_mass", group): -multipliers[index]
        for group, index in lift.rows.items() if multipliers[index]
    }, sum(weight * target for weight, target in constants))
    return row, value


def control():
    base, law = controls()
    detailed = AntisymmetricReferenceModel(quotient(base))
    compressed = collect_masses(law)
    aggregate = AggregateModel(detailed)
    projected = aggregate.project(compressed)
    verify_weights(aggregate, projected)
    lift = FixedAggregateModel(detailed, aggregate, projected)
    verify_weights(lift, compressed)
    # A row summing a positive shape and fixing all its aggregate masses
    # to zero is a direct Farkas obstruction. Test its lift and orientation.
    shaped = next(shape for shape, row in base.shapes.items() if base.targets[row] > 0)
    missing = {count: value for count, value in projected.items()
               if representative(collapse(count, 1), SIGN_EXCHANGE) != shaped}
    impossible = FixedAggregateModel(detailed, aggregate, missing)
    multipliers = [Q(0)] * len(impossible.targets)
    multipliers[detailed.shapes[shaped]] = -1
    for group, row in impossible.rows.items():
        if group[0] == shaped:
            multipliers[row] = 1
    certificate = {"equalities": list(map(str, multipliers)), "bounds": [], "caps": {}}
    cut, _ = lift_cut(impossible, certificate, 0)
    if evaluate(cut, features(missing, terms=master_terms)) <= cut.rhs:
        raise ValueError("Exact lift cut failed to reject the control")
    if evaluate(cut, features(projected, terms=master_terms)) != cut.rhs:
        raise ValueError("Exact lift cut changed the known Bell law")


def audit_master(aggregate, certificate, equalities, bounds, blocks):
    masses = recover(aggregate, certificate, equalities, bounds, terms=master_terms)
    check = audit(masses, equalities, bounds, blocks, terms=master_terms)
    if check["linear"]:
        raise ValueError(f"Exact aggregate linear violations: {check['linear']}")
    return masses, check


def numerical_control():
    from verify_four_copy_ame4 import ame4_count_law

    base = build_model(4)
    detailed = AntisymmetricReferenceModel(quotient(base))
    detailed, _ = strengthen_projection_caps(detailed)
    aggregate = AggregateModel(detailed)
    known = aggregate.project(collect_masses(ame4_count_law()))
    equalities, bounds, blocks = test_model(4, 2, Q(1, 9), pair_exchange=True, flat=True)
    cuts = initial_cuts(blocks)
    current = make_bounds(bounds, blocks, cuts)
    options = {"method": "highs-ds", "tolerance": 1e-8}
    equation_rows = exact_equation_basis(aggregate, equalities, master_terms)
    basis, weights, info = find_law(aggregate, equalities, current, 15, terms=master_terms,
                                    equality_rows=equation_rows, **options)
    if weights is None:
        raise ValueError(f"Four-qutrit aggregate numerical control failed: {info}")
    _, check = audit_master(aggregate, basis, equalities, current, blocks)
    status = "exact_aggregate_linear_feasible" if check["covariance"] else "exact_aggregate_feasible"
    record = {"cuts": cuts, "master_info": info, "aggregate_basis": basis, "block_audit": check}
    report = json.loads(json.dumps({"status": status, "rounds": [record]}))
    verify(base, detailed, aggregate, equalities, bounds, blocks, report)

    if len(known) == len(aggregate.cells):
        raise ValueError("The four-qutrit lift control must include a zero aggregate mass")
    lift = FixedAggregateModel(detailed, aggregate, known)
    basis, weights, info = find_law(lift, [], [], 15, terms=no_features, **options)
    if weights is None:
        raise ValueError(f"Four-qutrit detailed numerical control failed: {info}")
    verify_weights(AntisymmetricReferenceModel(base), split_masses(weights))
    if aggregate.project(weights) != known:
        raise ValueError("The reconstructed four-qutrit law has different aggregate masses")

    shape = next(iter(detailed.shapes))
    missing = {count: mass for count, mass in known.items() if aggregate_class(count, True)[0] != shape}
    impossible = FixedAggregateModel(detailed, aggregate, missing)
    dual, weights, info = find_law(impossible, [], [], 15, terms=no_features, **options)
    if weights is not None or "dual_target" not in info:
        raise ValueError(f"Four-qutrit Farkas numerical control failed: {info}")
    row, value = lift_cut(impossible, dual, 1)
    if evaluate(row, features(missing, terms=master_terms)) <= row.rhs:
        raise ValueError("The reconstructed lift cut failed to reject the control")
    if evaluate(row, features(known, terms=master_terms)) > row.rhs:
        raise ValueError("The reconstructed lift cut rejected the known four-qutrit law")
    print(json.dumps({"master": status, "exact_lift_support": len(basis["support_indices"]),
                      "zero_aggregate_targets": len(aggregate.cells) - len(known), "lift_dual": value}))


def recorded_cuts(record):
    return [(tuple(label), tuple(direction)) for label, direction in record["cuts"]]


def first_model_round(report, key):
    after_last = len(report["rounds"]) + 1
    first = report.get(key, after_last)
    if type(first) is not int or not 1 <= first <= after_last:
        raise ValueError(f"Invalid starting round for {key}")
    return first


def run(base, detailed, aggregate, equalities, bounds, blocks, prior, output, seconds, rounds, method, tolerance,
        *, resume=None, reference_spectral=False, projection_caps=False, aggregate_row_basis=False,
        coordinate_start=False):
    expanded = AntisymmetricReferenceModel(base)
    if resume is not None:
        report = json.loads(resume.read_text())
        status, learned, last_values, detailed = replay(base, detailed, aggregate, equalities, bounds, blocks, report)
        if status in ("exact_infeasible", "exact_joint_feasible"):
            raise ValueError(f"The seed archive already has a terminal certificate: {status}")
        cuts = recorded_cuts(report["rounds"][-1])
        if last_values is not None:
            add_cuts(cuts, blocks, last_values)
        report["resumed_rounds"] = len(report["rounds"])
    else:
        cuts = initial_cuts(blocks)
        if not coordinate_start:
            law, inherited_cuts = old_law(base, prior)
            projected = aggregate.project(collect_masses(law))
            inherited_cuts = [(tuple(label), tuple(direction)) for label, direction in inherited_cuts]
            cuts = list(dict.fromkeys(inherited_cuts + cuts))
            add_cuts(cuts, blocks, features(projected, terms=master_terms))
        learned = []
        report = {"status": "inconclusive", "aggregate_columns": len(aggregate.cells),
                  "detailed_columns": len(detailed.cells), "rounds": []}
    first = len(report["rounds"]) + 1
    if reference_spectral:
        report.setdefault("reference_spectral_from", first)
    if "reference_spectral_from" in report:
        bounds = strengthen_reference_bounds(bounds)
    if projection_caps:
        report.setdefault("projection_caps_from", first)
    if report.get("projection_caps_from") == first:
        detailed, report["projection_caps"] = strengthen_projection_caps(detailed)
    if aggregate_row_basis:
        report["aggregate_row_basis"] = True
    equation_rows = exact_equation_basis(aggregate, equalities, master_terms) if report.get("aggregate_row_basis") else None
    print(json.dumps({"start_round": first, "starting_covariance_cuts": len(cuts),
                      "starting_lift_cuts": len(learned), "reference_spectral": "reference_spectral_from" in report}),
          flush=True)
    if "projection_caps" in report:
        print(json.dumps(report["projection_caps"]), flush=True)
    for iteration in range(first, first+rounds):
        used = cuts.copy()
        current = make_bounds(bounds, blocks, used) + learned
        certificate, weights, info = find_law(aggregate, equalities, current, seconds,
                                             terms=master_terms, method=method, tolerance=tolerance,
                                             equality_rows=equation_rows)
        record = {"cuts": used, "master_info": info}
        report["rounds"].append(record)
        if weights is None:
            if "dual_target" in info:
                record["aggregate_dual"] = certificate
                report["status"] = "exact_infeasible"
            break
        try:
            weights, check = audit_master(aggregate, certificate, equalities, current, blocks)
        except ValueError as error:
            record["master_recovery_error"] = str(error)
            break
        info.pop("attempted_basis", None)
        record.update(aggregate_basis=certificate, block_audit=check)
        if report["status"] in ("inconclusive", "exact_aggregate_linear_feasible"):
            report["status"] = "exact_aggregate_linear_feasible" if check["covariance"] else "exact_aggregate_feasible"
        print(json.dumps({"iteration": iteration, "aggregate_basis": len(weights),
                          "failed_blocks": len(check["covariance"])}), flush=True)
        save(output, report)
        lift = FixedAggregateModel(detailed, aggregate, weights)
        certificate, detail, info = find_law(lift, [], [], seconds, terms=no_features,
                                           method=method, tolerance=tolerance)
        record["lift_info"] = info
        if detail is not None:
            verify_weights(lift, detail)
            verify_weights(expanded, split_masses(detail))
            record["detailed_basis"] = certificate
            info.pop("attempted_basis", None)
            report["status"] = "exact_joint_linear_feasible" if check["covariance"] else "exact_joint_feasible"
            if not check["covariance"]:
                break
        elif "dual_target" in info:
            row, _ = lift_cut(lift, certificate, iteration)
            learned.append(row)
            record["lift_dual"] = certificate
        add_cuts(cuts, blocks, features(weights, terms=master_terms))
        save(output, report)
        if cuts == used and "lift_dual" not in record:
            break
    save(output, report)
    print(json.dumps({"status": report["status"], "rounds": len(report["rounds"])}), flush=True)


def replay(base, detailed, aggregate, equalities, bounds, blocks, report):
    learned = []
    expanded = AntisymmetricReferenceModel(base)
    spectral_from = first_model_round(report, "reference_spectral_from")
    projection_caps_from = first_model_round(report, "projection_caps_from")
    status = "inconclusive"
    last_values = None
    for iteration, record in enumerate(report["rounds"], 1):
        if iteration == spectral_from:
            bounds = strengthen_reference_bounds(bounds)
        if iteration == projection_caps_from:
            detailed, stats = strengthen_projection_caps(detailed)
            if stats != report["projection_caps"]:
                raise ValueError("Replayed projection caps differ")
        current = make_bounds(bounds, blocks, record["cuts"]) + learned
        last_values = None
        if "aggregate_dual" in record:
            value = exact_dual(aggregate, equalities, current, record["aggregate_dual"], terms=master_terms)
            if value != record["master_info"]["dual_target"]:
                raise ValueError("Aggregate dual target mismatch")
            status = "exact_infeasible"
            break
        if "aggregate_basis" not in record:
            continue
        masses, check = audit_master(aggregate, record["aggregate_basis"], equalities, current, blocks)
        last_values = features(masses, terms=master_terms)
        if json.loads(json.dumps(check)) != record["block_audit"]:
            raise ValueError("Aggregate block audit mismatch")
        if status in ("inconclusive", "exact_aggregate_linear_feasible"):
            status = "exact_aggregate_linear_feasible" if check["covariance"] else "exact_aggregate_feasible"
        lift = FixedAggregateModel(detailed, aggregate, masses)
        if "lift_dual" in record:
            row, value = lift_cut(lift, record["lift_dual"], iteration)
            if value != record["lift_info"]["dual_target"]:
                raise ValueError("Detailed lift dual target mismatch")
            learned.append(row)
        if "detailed_basis" in record:
            weights = recover(lift, record["detailed_basis"], [], [], terms=no_features)
            verify_weights(expanded, split_masses(weights))
            status = "exact_joint_linear_feasible" if check["covariance"] else "exact_joint_feasible"
    if status != report["status"] or status == "inconclusive":
        raise ValueError("The archive has no final certificate or its outcome did not replay")
    return status, learned, last_values, detailed


def verify(base, detailed, aggregate, equalities, bounds, blocks, report):
    return replay(base, detailed, aggregate, equalities, bounds, blocks, report)[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--control", action="store_true")
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    seeds = parser.add_mutually_exclusive_group()
    seeds.add_argument("--prior", type=Path)
    seeds.add_argument("--resume", type=Path)
    parser.add_argument("--reference-spectral", action="store_true")
    parser.add_argument("--projection-caps", action="store_true")
    parser.add_argument("--aggregate-row-basis", action="store_true")
    parser.add_argument("--seconds", type=float, default=120)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--solver", default="highs-ds", choices=("highs-ipm", "highs-ds"))
    parser.add_argument("--solver-tolerance", type=float, default=1e-8)
    args = parser.parse_args()
    control()
    if args.control:
        print("Exact Bell aggregate, detailed lift, and Farkas cut controls passed")
        numerical_control()
        return
    base = build_model(11)
    detailed = AntisymmetricReferenceModel(quotient(base))
    aggregate = AggregateModel(detailed)
    equalities, bounds, blocks = test_model(11, 5, Q(1, 729), pair_exchange=True, flat=True)
    if args.verify:
        report = json.loads(args.verify.read_text())
        status = verify(base, detailed, aggregate, equalities, bounds, blocks, report)
        print(json.dumps({"verified": status}))
        return
    if not (args.prior or args.resume) or min(args.seconds, args.rounds, args.solver_tolerance) <= 0:
        parser.error("--prior or --resume and positive solver limits are required")
    if args.resume and args.resume.resolve() == args.output.resolve():
        parser.error("--resume and --output must be separate files")
    run(base, detailed, aggregate, equalities, bounds, blocks, args.prior, args.output, args.seconds,
        args.rounds, args.solver, args.solver_tolerance, resume=args.resume,
        reference_spectral=args.reference_spectral, projection_caps=args.projection_caps,
        aggregate_row_basis=args.aggregate_row_basis)


if __name__ == "__main__":
    main()
