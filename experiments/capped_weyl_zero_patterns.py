"""Test two increasingly strong linear relaxations of the covering-zero condition."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
import sympy as sp

from weyl_zero_patterns import geometry, verify_linear


def verify_capped(weights, equations, planes, joint_caps):
    if not verify_linear(weights, equations, planes) or max(weights) > Fraction(1, 4):
        return False
    if joint_caps:
        for line in planes:
            zero_count = sum(weights[r] == 0 for r in line)
            bound = {1: Fraction(7, 12), 2: Fraction(1, 3)}.get(zero_count, Fraction(1, 4))
            if sum(weights[r] for r in line) > bound:
                return False
    return True


def model(equations, planes, joint_caps):
    """The first 40 variables are weights, and the next 40 indicate zeros."""
    zero = np.zeros((40, 40))
    identity = np.eye(40)
    incidence = np.zeros((40, 40))
    for i, line in enumerate(planes):
        incidence[i, line] = 1
    constraints = [
        LinearConstraint(np.hstack((equations, zero)), 1, 1),
        LinearConstraint(np.hstack((4 * identity, identity)), 0, 1),
        LinearConstraint(np.hstack((zero, incidence)), 1, 4),
    ]
    if joint_caps:
        constraints.append(LinearConstraint(np.hstack((12 * incidence, zero)), 0, 7))
        pair_bounds = []
        for row, line in zip(incidence, planes):
            for a, b in combinations(line, 2):
                pair = 3 * (identity[a] + identity[b])
                pair_bounds.append(np.r_[12 * row, pair])
        constraints.append(LinearConstraint(np.array(pair_bounds), 0, 10))
    return constraints


def rationalize(solution, equations, planes, joint_caps, constraints):
    weights = [Fraction(float(w)).limit_denominator(100000) for w in solution[:40]]
    if verify_capped(weights, equations, planes, joint_caps):
        return weights

    # Recover a rational solution of the active affine constraints.
    active_rows = []
    active_values = []
    for constraint in constraints:
        for row, low, high in zip(constraint.A, constraint.lb, constraint.ub):
            value = row @ solution
            bound = low if abs(value - low) < 1e-7 else high
            if abs(value - bound) >= 1e-7:
                continue
            fixed_binary = row[40:] @ np.rint(solution[40:])
            active_rows.append(row[:40].astype(int).tolist())
            active_values.append(int(round(bound - fixed_binary)))
    try:
        point, params = sp.Matrix(active_rows).gauss_jordan_solve(sp.Matrix(active_values))
    except ValueError:
        return None
    if len(params):
        return None
    weights = [Fraction(int(w.p), int(w.q)) for w in point]
    return weights if verify_capped(weights, equations, planes, joint_caps) else None


def search(equations, planes, joint_caps, time_limit):
    constraints = model(equations, planes, joint_caps)
    lower = np.zeros(80)
    lower[40] = 1  # A symplectic change of coordinates can send a zero ray to ray 0.
    upper = np.r_[np.full(40, 0.25), np.ones(40)]
    result = milp(
        np.zeros(80), integrality=np.r_[np.zeros(40), np.ones(40)],
        bounds=Bounds(lower, upper), constraints=constraints,
        options={"time_limit": time_limit},
    )
    weights = None
    if result.x is not None:
        weights = rationalize(result.x, equations, planes, joint_caps, constraints)
    return {
        "scipy_status": result.status,
        "message": result.message,
        "milp_nodes": getattr(result, "mip_node_count", None),
        "weights": None if weights is None else [str(w) for w in weights],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seconds", type=int, default=40)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    _, perpendicular, planes = geometry()
    equations = perpendicular - 3 * np.eye(40, dtype=int)
    variants = {"weight_cap": False, "with_joint_caps": True}
    if args.verify:
        report = json.loads(args.output.read_text())
        for name, joint_caps in variants.items():
            candidate = report[name]["weights"]
            if candidate is not None:
                weights = [Fraction(w) for w in candidate]
                if not verify_capped(weights, equations, planes, joint_caps):
                    raise SystemExit(f"Invalid exact witness for {name}")
                print(f"Verified {name}, with {sum(w == 0 for w in weights)} zeros")
        return
    report = {}
    for name, joint_caps in variants.items():
        report[name] = search(equations, planes, joint_caps, args.seconds)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({name: report[name]}), flush=True)


if __name__ == "__main__":
    main()
