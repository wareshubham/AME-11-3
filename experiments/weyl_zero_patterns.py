"""Look for a covering Weyl zero set in the linear and pure-state models."""

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, least_squares, linprog, milp
import sympy as sp


def geometry():
    """Use the same ray order as the Lean development."""
    rays = [
        tuple([0] * (3 - length) + [1] + list(reversed(tail)))
        for length in (3, 2, 1, 0)
        for tail in product(range(3), repeat=length)
    ]
    index = {ray: i for i, ray in enumerate(rays)}
    points = np.array(rays, dtype=int)
    shifts = points[:, :2]
    phases = points[:, 2:]
    perpendicular = (shifts @ phases.T - phases @ shifts.T) % 3 == 0
    planes = set()
    for i, j in combinations(range(40), 2):
        if not perpendicular[i, j]:
            continue
        line = [i, j]
        for sign in (1, -1):
            ray = (points[i] + sign * points[j]) % 3
            ray = next(x for x in ray if x) * ray % 3
            line.append(index[tuple(ray)])
        planes.add(tuple(sorted(line)))
    assert len(planes) == 40 and all(len(set(line)) == 4 for line in planes)
    return rays, perpendicular.astype(int), np.array(sorted(planes), dtype=int)


def verify_linear(weights, equations, planes):
    return (
        len(weights) == 40
        and all(0 <= w <= 1 for w in weights)
        and sum(weights) == 4
        and all(sum(w * int(a) for w, a in zip(weights, row)) == 1 for row in equations)
        and all(any(weights[r] == 0 for r in line) for line in planes)
    )


def exact_linear_weights(approximate, equations, planes):
    weights = [Fraction(float(w)).limit_denominator(10000) for w in approximate]
    if verify_linear(weights, equations, planes):
        return weights

    tight = np.flatnonzero((approximate < 1e-7) | (approximate > 1 - 1e-7))
    matrix = sp.Matrix(equations.tolist()).col_join(sp.eye(40)[tight.tolist(), :])
    rhs = sp.ones(40, 1).col_join(sp.Matrix([int(approximate[i] > 0.5) for i in tight]))
    solution, parameters = matrix.gauss_jordan_solve(rhs)
    if len(parameters) != 0:
        return None
    weights = [Fraction(int(w.p), int(w.q)) for w in solution]
    return weights if verify_linear(weights, equations, planes) else None


def find_linear(equations, planes):
    # Try the explicit 11-ray cover already verified in Lean.
    cover = [0, 1, 12, 13, 14, 4, 5, 6, 8, 29, 36]
    bounds = [(0, 0) if i in cover else (0, 1) for i in range(40)]
    first = linprog(np.zeros(40), A_eq=equations, b_eq=np.ones(40), bounds=bounds)
    if first.x is not None:
        witness = exact_linear_weights(first.x, equations, planes)
        if witness is not None:
            return witness, {"explicit_cover_status": first.status}

    # Binary coordinates select one or more exact zeros on every plane.
    incidence = np.zeros((40, 40))
    for i, line in enumerate(planes):
        incidence[i, line] = 1
    zero = np.zeros((40, 40))
    identity = np.eye(40)
    constraints = [
        LinearConstraint(np.hstack((equations, zero)), 1, 1),
        LinearConstraint(np.hstack((identity, identity)), 0, 1),
        LinearConstraint(np.hstack((zero, incidence)), 1, 4),
    ]
    result = milp(
        np.r_[np.zeros(40), np.ones(40)],
        integrality=np.r_[np.zeros(40), np.ones(40)],
        bounds=Bounds(0, 1),
        constraints=constraints,
        options={"time_limit": 35},
    )
    witness = None if result.x is None else exact_linear_weights(result.x[:40], equations, planes)
    return witness, {"explicit_cover_status": first.status, "milp_status": result.status}


def displacement_matrices(rays):
    points = np.array(list(product(range(3), repeat=2)))
    operators = np.zeros((40, 9, 9), dtype=complex)
    for i, (x0, x1, z0, z1) in enumerate(rays):
        shifted = (points + np.array([x0, x1])) % 3
        target = 3 * shifted[:, 0] + shifted[:, 1]
        phase = np.exp((2j * np.pi / 3) * (points @ np.array([z0, z1])))
        operators[i, target, np.arange(9)] = phase
    return operators


def search_pure(rays, planes, prescribed, seed, restarts):
    operators = displacement_matrices(rays)
    rng = np.random.default_rng(seed)
    opposite = np.array([0, 2, 1, 6, 8, 7, 3, 5, 4])
    odd = np.eye(9)[:, [1, 3, 4, 5]] - np.eye(9)[:, opposite[[1, 3, 4, 5]]]
    even = np.column_stack(
        [np.eye(9)[:, 0], np.eye(9)[:, [1, 3, 4, 5]] + np.eye(9)[:, opposite[[1, 3, 4, 5]]]]
    )
    spaces = {
        "real odd": odd,
        "real even": even,
        "complex odd": np.c_[odd, 1j * odd],
        "complex even": np.c_[even, 1j * even],
        "real": np.eye(9),
        "complex": np.c_[np.eye(9), 1j * np.eye(9)],
    }
    best = {}
    for i in range(restarts):
        name = list(spaces)[i % len(spaces)]
        basis = spaces[name]
        parameter = rng.normal(size=basis.shape[1])
        parameter /= np.linalg.norm(basis @ parameter)
        enforce_prescribed = bool(len(prescribed)) and i % 18 >= 12

        def residual(parameter, jacobian=False):
            state = basis @ parameter
            overlaps = operators @ state
            expectations = overlaps @ state.conj()
            selected = (
                prescribed
                if enforce_prescribed
                else planes[np.arange(len(planes)), np.argmin(abs(expectations[planes]), axis=1)]
            )
            if jacobian:
                derivative = overlaps @ basis.conj() + (state.conj() @ operators) @ basis
                derivative = derivative[selected]
                norm_gradient = 2 * (state.conj() @ basis).real
                return np.vstack([derivative.real, derivative.imag, norm_gradient])
            values = expectations[selected]
            return np.r_[values.real, values.imag, np.vdot(state, state).real - 1]

        result = least_squares(
            residual, parameter, jac=lambda p: residual(p, jacobian=True),
            method="lm", max_nfev=350, ftol=1e-11, xtol=1e-11, gtol=1e-11,
        )
        state = basis @ result.x
        if np.linalg.norm(state) < 1e-12:
            continue
        state /= np.linalg.norm(state)
        residual_max = float(np.min(abs(((operators @ state) @ state.conj())[planes]), axis=1).max())
        if name not in best or residual_max < best[name]:
            best[name] = residual_max
        if residual_max < 1e-9:
            state /= state[np.argmax(abs(state))]
            return best, {
                "attempt": i + 1,
                "space": name,
                "max_plane_min_expectation": residual_max,
                "unnormalized_vector": [[float(c.real), float(c.imag)] for c in state],
            }
    return best, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", type=int, default=113)
    parser.add_argument("--restarts", type=int, default=2400)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    rays, perpendicular, planes = geometry()
    equations = perpendicular - 3 * np.eye(40, dtype=int)
    if args.verify:
        weights = [Fraction(w) for w in json.loads(args.output.read_text())["linear_weights"]]
        if not verify_linear(weights, equations, planes):
            raise SystemExit("Invalid exact linear witness")
        print(f"Verified exact linear witness with {sum(w == 0 for w in weights)} zeros")
        return

    witness, statuses = find_linear(equations, planes)
    report = {
        "linear_statuses": statuses,
        "linear_weights": None if witness is None else [str(w) for w in witness],
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    prescribed = [] if witness is None else [i for i, w in enumerate(witness) if w == 0]
    best, candidate = search_pure(rays, planes, np.array(prescribed, dtype=int), args.seed, args.restarts)
    report.update({"seed": args.seed, "restarts": args.restarts, "best_residuals": best, "pure_candidate": candidate})
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
