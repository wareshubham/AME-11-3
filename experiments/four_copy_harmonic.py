"""Screen the shared-postselection law against all local Haar harmonic orders."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
import json
from math import comb, prod
from pathlib import Path

from four_copy_pair_exchange import (
    AntisymmetricReferenceModel, SIGN_EXCHANGE, collect_masses, exchanged, quotient, split_masses,
)
from four_copy_paired_swaps import multinomial, per_swap_word, verify_weights
from four_copy_postselection import (
    Row, audit, build_model, collapse, controls, covariance_cut, evaluate, exact_dual,
    features, find_law, grouped_program, initial_cuts, make_bounds, negative_direction,
    postselection_terms, recover, rows, scaled_matrices, sign_shapes,
)


# Positive multiples 900 J_1 and 8100 J_2 in the three ++ sectors.
FIRST = (4, -2, -5)
SECOND = (1, -3, 5)


@cache
def harmonic_polynomial(counts):
    polynomial = {(0, 0): 1}
    for multiplicity, first, second in zip(counts, FIRST, SECOND, strict=True):
        for _ in range(multiplicity):
            expanded = Counter(polynomial)
            for (k, h), coefficient in polynomial.items():
                expanded[k+1, h] += first * coefficient
                expanded[k+1, h+1] += second * coefficient
            polynomial = expanded
    return tuple((key, value) for key, value in sorted(polynomial.items()) if key[0] and value)


def terms(count):
    yield from postselection_terms(count)
    shape = collapse(count, 1)
    for (k, h), coefficient in harmonic_polynomial((count[0], count[1], count[4])):
        yield (k, h, shape), coefficient


def orbit_terms(count):
    combined = Counter(dict(terms(count)))
    combined.update(dict(terms(exchanged(count))))
    yield from combined.items()


def aggregate_class(count, reciprocal_shape):
    sign = collapse(count, 1)
    if reciprocal_shape:
        sign = min(sign, exchanged(sign, SIGN_EXCHANGE))
    return sign, count[0], count[1], count[4]


def lift(row, h, family):
    k = row.label[0]
    return Row(family, (k, h, *row.label[1:]),
               {(k, h, shape): value / comb(k, h) for (_, shape), value in row.coefficients.items()},
               Q(0))


def harmonic_rows(equalities, blocks):
    # A shift by a constant is annihilated in every nonzero harmonic order.
    # The unsigned (t=0) equation together with the even-parity equations
    # is equivalent to the full character kernel condition at each t.
    linear = [
        lift(row, h, "harmonic_kernel" if row.family == "conditional" else "harmonic_transpose")
        for row in equalities for h in range(row.label[0]+1)
    ]
    cones = [
        ((k, j, h), [[lift(row, h, "harmonic") for row in line] for line in block])
        for (k, j), block in blocks for h in range(k+1)
    ]
    return linear, cones


def test_model(n, order, overlap, *, pair_exchange=False, flat=False):
    eq, ub, blocks = rows(n, order, overlap)
    extra, harmonic = harmonic_rows(eq, blocks)
    eq += extra
    blocks += harmonic
    if flat:
        swap = per_swap_word(n)
        for shape in sign_shapes(n, swap):
            if not shape[0]:
                continue
            eq.append(Row("first_harmonic_zero", (shape,), {(1, 0, shape): Q(1)}, Q(0)))
            entry_scale = Q(1, multinomial(shape)*shape[0])
            weight = swap[shape[1]+shape[3]] * swap[shape[2]+shape[3]]
            ub.append(Row("flat_lower", (shape,), {(1, shape): -entry_scale}, -Q(7, 18)*weight))
            ub.append(Row("flat_upper", (shape,), {(1, shape): entry_scale}, Q(5, 9)*weight))
    if pair_exchange:
        # Integer orbit features include both representatives. Each contributes
        # half the total orbit mass, even when the two representatives agree.
        def half(row):
            return row._replace(coefficients={key: value/2 for key, value in row.coefficients.items()})

        eq = [half(row) for row in eq if row.family not in ("transpose", "harmonic_transpose")]
        ub = [half(row) for row in ub]
        blocks = [(label, [[half(row) for row in line] for line in block]) for label, block in blocks]
    return eq, ub, blocks


def control(check_aggregate=False):
    model, masses = controls()
    equalities, bounds, blocks = test_model(2, 1, Q(1, 3))
    if audit(masses, equalities, bounds, blocks, terms=terms) != {"linear": {}, "covariance": []}:
        raise ValueError("Exact Bell harmonic audit failed")

    # Compare every coefficient for four labeled ++ sites against explicit
    # assignments of the two harmonic orders.
    population = (0, 0, 1, 2)
    actual = dict(harmonic_polynomial((2, 1, 1)))
    actual[0, 0] = 1
    for k in range(1, 5):
        for h in range(k+1):
            expected = sum(prod(FIRST[population[i]] for i in assignment[:k-h])
                           * prod(SECOND[population[i]] for i in assignment[k-h:])
                           for assignment in permutations(range(4), k))
            multiplicity = prod(range(1, k-h+1)) * prod(range(1, h+1))
            if expected != multiplicity * actual.get((k, h), 0):
                raise ValueError("Harmonic feature coefficient disagrees with direct assignments")
        restored = sum(
            comb(4-l, k-l) * Q(5, 12)**(k-l) * Q(2, 15)**(l-h) * Q(1, 20)**h
            * actual.get((l, h), 0)
            for l in range(k+1) for h in range(l+1)
        )
        if restored != comb(2, k):
            raise ValueError("Haar harmonic features did not recover identical-ray postselection")
    values = features(masses, terms=terms)
    harmonic = dict(blocks)
    for h, expected in enumerate((Q(50, 9), Q(0), Q(100, 27))):
        row = harmonic[(2, 0, h)][0][0]
        if evaluate(row, values) != expected:
            raise ValueError("Bell harmonic norm differs from the direct local operator trace")
    combined = collect_masses(masses)
    if split_masses(combined) != masses:
        raise ValueError("Bell exchange projection changed the count probabilities")
    compressed = quotient(model)
    verify_weights(compressed, combined)
    verify_weights(AntisymmetricReferenceModel(model), masses)
    verify_weights(AntisymmetricReferenceModel(compressed), combined)
    eq, ub, cones = test_model(2, 1, Q(1, 3), pair_exchange=True, flat=True)
    if audit(combined, eq, ub, cones, terms=orbit_terms) != {"linear": {}, "covariance": []}:
        raise ValueError("Bell orbit or flat-marginal audit failed")
    if check_aggregate:
        import numpy as np

        bounded = make_bounds(ub, cones, initial_cuts(cones))
        A, B, a, b, *_ = scaled_matrices(compressed, eq, bounded, terms=orbit_terms)
        C, D, c, d, retained, _ = grouped_program(
            compressed, eq, A, B, a, b, orbit_terms, lambda count: aggregate_class(count, True)
        )
        test = np.arange(1, A.shape[1]+1, dtype=float)
        linked = np.r_[test, C[len(retained):, :A.shape[1]] @ test]
        if (not np.allclose((C @ linked)[:len(retained)], (A @ test)[retained])
                or not np.allclose((C @ linked)[len(retained):], 0)
                or not np.allclose(D @ linked, B @ test)
                or not np.allclose(c[:len(retained)], a[retained]) or not np.allclose(d, b)):
            raise ValueError("Aggregate Bell columns did not reproduce the original rows")
    return model


def old_law(model, path):
    saved = json.loads(path.read_text())
    equalities, bounds, blocks = rows(11, 5, Q(1, 729))
    return recover(model, saved["certificate"], equalities,
                   make_bounds(bounds, blocks, saved["cuts"])), saved["cuts"]


def add_cuts(cuts, blocks, values):
    import numpy as np

    seen = set(cuts)
    for label, block in blocks:
        exact = negative_direction(block, values)
        if exact is None:
            continue
        matrix = [[evaluate(row, values) - row.rhs for row in line] for line in block]
        scale = max(abs(value) for line in matrix for value in line)
        numeric = np.asarray([[float(value / scale) for value in line] for line in matrix])
        _, vectors = np.linalg.eigh((numeric + numeric.T) / 2)
        minimum = tuple(Q(float(value)) for value in vectors[:, 0])
        for direction in (minimum, exact):
            peak = max(map(abs, direction))
            signed = next(value for value in direction if value)
            peak = peak if signed > 0 else -peak
            for mesh in (10**5, 10**9, 10**13):
                simple = tuple(round(v * mesh / peak) for v in direction)
                candidate = label, simple
                if candidate in seen:
                    continue
                cut = covariance_cut(label, block, simple)
                if evaluate(cut, values) > cut.rhs:
                    cuts.append(candidate)
                    seen.add(candidate)
                    break
            else:
                continue
            break


def save(path, report):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def run(model, equalities, bounds, blocks, prior, output, seconds, rounds, *, base, feature_terms,
        pair_exchange, flat, aggregate, method, tolerance):
    law, inherited_cuts = old_law(base, prior)
    if pair_exchange:
        law = collect_masses(law)
    reference = isinstance(model, AntisymmetricReferenceModel)
    expanded_model = AntisymmetricReferenceModel(base) if reference and pair_exchange else base
    report = {
        "status": "inconclusive",
        "equalities": dict(Counter(row.family for row in equalities)),
        "scalar_bounds": len(bounds),
        "subset_blocks": sum(len(label) == 2 for label, _ in blocks),
        "haar_harmonic_blocks": sum(len(label) == 3 for label, _ in blocks),
        "prior_audit": audit(law, equalities, bounds, blocks, terms=feature_terms),
        "probability_columns": len(model.cells),
        "pair_exchange": pair_exchange,
        "flat_marginals": flat,
        "aggregate_features": aggregate,
        "antisymmetric_reference": reference,
        "solver": method,
        "solver_tolerance": tolerance,
        "rounds": [],
    }
    if reference:
        start = len(model.base.targets)
        remaining = model.targets[start:]
        for count, value in law.items():
            if value:
                for row, coefficient in model.equalities(count):
                    if row >= start:
                        remaining[row-start] -= coefficient * value
        violations = [label for label, gap in zip(model.labels, remaining, strict=True) if gap]
        report["reference_rows"] = len(remaining)
        report["reference_violations_in_prior"] = len(violations)
        report["reference_violation_examples"] = violations[:5]
    save(output, report)
    print(json.dumps(report), flush=True)
    cuts = list(dict.fromkeys([(tuple(label), tuple(direction)) for label, direction in inherited_cuts]
                              + initial_cuts(blocks)))
    add_cuts(cuts, blocks, features(law, terms=feature_terms))
    def group_key(count):
        return aggregate_class(count, pair_exchange)

    for _ in range(rounds):
        # Preserve the last successful exact certificate if the next solve is interrupted.
        used_cuts = cuts.copy()
        linear_bounds = make_bounds(bounds, blocks, used_cuts)
        certificate, weights, info = find_law(
            model, equalities, linear_bounds, seconds, terms=feature_terms,
            group_key=group_key if aggregate else None, method=method, tolerance=tolerance
        )
        report["rounds"].append(info)
        if weights is None:
            if "dual_target" in info:
                report.update(status="exact_infeasible", certificate=certificate, cuts=used_cuts,
                              dual_target=info["dual_target"])
            elif "attempted_basis" in info:
                info["attempted_cuts"] = used_cuts
            break
        if pair_exchange:
            verify_weights(expanded_model, split_masses(weights))
        check = audit(weights, equalities, linear_bounds, blocks, terms=feature_terms)
        if check["linear"]:
            values = features(weights, terms=feature_terms)
            errors = [(row.label, evaluate(row, values)-row.rhs) for row in equalities]
            info.update(exact_linear_failures=check["linear"], attempted_cuts=used_cuts,
                        failed_equality_examples=[label for label, error in errors if error][:10],
                        max_exact_equality_gap_rounded=float(max(abs(error) for _, error in errors)))
            break
        info.pop("attempted_basis", None)
        report.update(status="exact_linear_feasible" if check["covariance"] else "exact_feasible",
                      final_audit=check, certificate=certificate, cuts=used_cuts)
        save(output, report)
        print(json.dumps({"round_audit": check, "basis": len(weights)}), flush=True)
        if not check["covariance"]:
            break
        add_cuts(cuts, blocks, features(weights, terms=feature_terms))
        if cuts == used_cuts:
            break
    save(output, report)
    print(json.dumps({"status": report["status"], "rounds": len(report["rounds"])}), flush=True)


def verify(model, equalities, bounds, blocks, saved, *, base, feature_terms):
    if saved["status"] == "inconclusive":
        raise ValueError("The run has no final certificate")
    linear_bounds = make_bounds(bounds, blocks, saved["cuts"])
    if saved["status"] == "exact_infeasible":
        value = exact_dual(model, equalities, linear_bounds, saved["certificate"], terms=feature_terms)
        if value != saved["dual_target"]:
            raise ValueError("Exact dual target mismatch")
        return
    law = recover(model, saved["certificate"], equalities, linear_bounds, terms=feature_terms)
    if saved.get("pair_exchange", False):
        expanded_model = AntisymmetricReferenceModel(base) if saved.get("antisymmetric_reference", False) else base
        verify_weights(expanded_model, split_masses(law))
    result = audit(law, equalities, linear_bounds, blocks, terms=feature_terms)
    if json.loads(json.dumps(result)) != saved["final_audit"] or result["linear"]:
        raise ValueError("Exact witness audit mismatch")
    if bool(result["covariance"]) != (saved["status"] == "exact_linear_feasible"):
        raise ValueError("Exact witness status mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--control", action="store_true")
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--prior", type=Path)
    parser.add_argument("--seconds", type=float, default=120)
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--pair-exchange", action="store_true")
    parser.add_argument("--flat-marginals", action="store_true")
    parser.add_argument("--aggregate-features", action="store_true")
    parser.add_argument("--antisymmetric-reference", action="store_true")
    parser.add_argument("--solver", default="highs-ipm", choices=("highs-ipm", "highs-ds"))
    parser.add_argument("--solver-tolerance", type=float, default=1e-9)
    args = parser.parse_args()
    control(check_aggregate=args.control)
    if args.control:
        print("Exact Bell law, harmonic traces, labeled assignments, pair exchange, and aggregate controls passed")
        return
    saved = json.loads(args.verify.read_text()) if args.verify else None
    if saved is not None:
        if args.pair_exchange and not saved.get("pair_exchange", False):
            parser.error("The certificate did not use --pair-exchange")
        if args.flat_marginals and not saved.get("flat_marginals", False):
            parser.error("The certificate did not use --flat-marginals")
        if args.antisymmetric_reference and not saved.get("antisymmetric_reference", False):
            parser.error("The certificate did not use --antisymmetric-reference")
        args.pair_exchange = saved.get("pair_exchange", False)
        args.flat_marginals = saved.get("flat_marginals", False)
        args.antisymmetric_reference = saved.get("antisymmetric_reference", False)
    base = build_model(11)
    model = quotient(base) if args.pair_exchange else base
    if args.antisymmetric_reference:
        model = AntisymmetricReferenceModel(model)
    feature_terms = orbit_terms if args.pair_exchange else terms
    eq, ub, blocks = test_model(11, 5, Q(1, 729),
                                pair_exchange=args.pair_exchange, flat=args.flat_marginals)
    if saved is not None:
        verify(model, eq, ub, blocks, saved, base=base, feature_terms=feature_terms)
        print(json.dumps({"verified": saved["status"]}))
        return
    if not args.prior or args.seconds <= 0 or args.rounds <= 0 or args.solver_tolerance <= 0:
        parser.error("--prior and positive solver budgets are required")
    run(model, eq, ub, blocks, args.prior, args.output, args.seconds, args.rounds,
        base=base, feature_terms=feature_terms, pair_exchange=args.pair_exchange, flat=args.flat_marginals,
        aggregate=args.aggregate_features, method=args.solver, tolerance=args.solver_tolerance)


if __name__ == "__main__":
    main()
