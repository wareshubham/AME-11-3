"""Screen the shared-postselection law against all local Haar harmonic orders."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
import json
from math import comb, prod
from pathlib import Path

from four_copy_postselection import (
    Row, audit, build_model, collapse, controls, covariance_cut, evaluate, exact_dual,
    features, find_law, initial_cuts, make_bounds, negative_direction, postselection_terms,
    recover, rows,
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


def test_model(n, order, overlap):
    eq, ub, blocks = rows(n, order, overlap)
    extra, harmonic = harmonic_rows(eq, blocks)
    return eq + extra, ub, blocks + harmonic


def control():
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


def run(model, equalities, bounds, blocks, prior, output, seconds, rounds):
    law, inherited_cuts = old_law(model, prior)
    report = {
        "status": "inconclusive",
        "equalities": dict(Counter(row.family for row in equalities)),
        "scalar_bounds": len(bounds),
        "subset_blocks": sum(len(label) == 2 for label, _ in blocks),
        "haar_harmonic_blocks": sum(len(label) == 3 for label, _ in blocks),
        "prior_audit": audit(law, equalities, bounds, blocks, terms=terms),
        "rounds": [],
    }
    save(output, report)
    print(json.dumps(report), flush=True)
    cuts = list(dict.fromkeys([(tuple(label), tuple(direction)) for label, direction in inherited_cuts]
                              + initial_cuts(blocks)))
    add_cuts(cuts, blocks, features(law, terms=terms))
    for _ in range(rounds):
        # Preserve the last successful exact certificate if the next solve is interrupted.
        used_cuts = cuts.copy()
        linear_bounds = make_bounds(bounds, blocks, used_cuts)
        certificate, weights, info = find_law(model, equalities, linear_bounds, seconds, terms=terms)
        report["rounds"].append(info)
        if weights is None:
            if "dual_target" in info:
                report.update(status="exact_infeasible", certificate=certificate, cuts=used_cuts,
                              dual_target=info["dual_target"])
            elif "attempted_basis" in info:
                info["attempted_cuts"] = used_cuts
            break
        check = audit(weights, equalities, linear_bounds, blocks, terms=terms)
        if check["linear"]:
            values = features(weights, terms=terms)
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
        add_cuts(cuts, blocks, features(weights, terms=terms))
        if cuts == used_cuts:
            break
    save(output, report)
    print(json.dumps({"status": report["status"], "rounds": len(report["rounds"])}), flush=True)


def verify(model, equalities, bounds, blocks, saved):
    if saved["status"] == "inconclusive":
        raise ValueError("The run has no final certificate")
    linear_bounds = make_bounds(bounds, blocks, saved["cuts"])
    if saved["status"] == "exact_infeasible":
        value = exact_dual(model, equalities, linear_bounds, saved["certificate"], terms=terms)
        if value != saved["dual_target"]:
            raise ValueError("Exact dual target mismatch")
        return
    law = recover(model, saved["certificate"], equalities, linear_bounds, terms=terms)
    result = audit(law, equalities, linear_bounds, blocks, terms=terms)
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
    args = parser.parse_args()
    control()
    if args.control:
        print("Exact Bell law, harmonic traces, and assignment controls passed")
        return
    model = build_model(11)
    eq, ub, blocks = test_model(11, 5, Q(1, 729))
    if args.verify:
        saved = json.loads(args.verify.read_text())
        verify(model, eq, ub, blocks, saved)
        print(json.dumps({"verified": saved["status"]}))
        return
    if not args.prior or args.seconds <= 0 or args.rounds <= 0:
        parser.error("--prior and positive solver budgets are required")
    run(model, eq, ub, blocks, args.prior, args.output, args.seconds, args.rounds)


if __name__ == "__main__":
    main()
