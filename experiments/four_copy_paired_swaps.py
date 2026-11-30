"""Screen the four-copy paired-swap count law and replay rational certificates."""

import argparse
from array import array
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations
import json
from math import comb, prod
from pathlib import Path

from three_copy_fine_budget import compositions, exact_weights, subcounts
from three_copy_realignment import multinomial
from three_copy_swap_realignment import per_swap_word


# Irrep order: (4), (3,1), (2,2), (2,1,1). Sign order: ++, -+, +-, --.
OUTCOMES = (
    (0, 0, 15, (1,)),
    (1, 0, 15, (1, 1, -1, -1)),
    (1, 1, 15, (1, -1, 0, 0)),
    (1, 2, 15, (0, 0, 1, -1)),
    (2, 0, 6, (2, -1, -1)),
    (2, 3, 6, (0, 1, -1)),
    (3, 3, 3, (1, 1, -1, -1)),
    (3, 2, 3, (1, -1, 0, 0)),
    (3, 1, 3, (0, 0, 1, -1)),
)
PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def twice_matrix_coefficients():
    coefficients = []
    for perm in permutations(range(4)):
        pairing_action = [
            PAIRINGS.index(tuple(sorted(tuple(sorted(perm[i] for i in pair)) for pair in pairing)))
            for pairing in PAIRINGS
        ]
        sign = (-1) ** sum(perm[i] > perm[j] for i in range(4) for j in range(i + 1, 4))
        actions = ((0,), perm, pairing_action, perm)
        row = []
        for irrep, _, _, vector in OUTCOMES:
            dot = sum(vector[i] * vector[j] for i, j in enumerate(actions[irrep]))
            factor = sign if irrep == 3 else 1
            coefficient = Fraction(2 * factor * dot, sum(value**2 for value in vector))
            if coefficient.denominator != 1:
                raise ValueError("A local coefficient is not a half-integer")
            row.append(int(coefficient))
        coefficients.append(tuple(row))
    return coefficients


def collapse(count, field):
    collapsed = [0] * 4
    for mass, outcome in zip(count, OUTCOMES, strict=True):
        collapsed[outcome[field]] += mass
    return tuple(collapsed)


@dataclass
class Model:
    order: int
    cells: list
    shapes: dict
    moments: dict
    targets: list
    caps: list
    groups: dict

    def equalities(self, count):
        yield self.shapes[collapse(count, 1)], 1
        for sample, coefficient in subcounts(count, self.order):
            yield self.moments[sample], coefficient

    def cap_row(self, cell_index):
        cap = self.caps[cell_index]
        for neighbor in self.groups[collapse(self.cells[cell_index], 0)]:
            coefficient = (cap.denominator if neighbor == cell_index else 0) - cap.numerator
            if coefficient:
                yield neighbor, coefficient


def build_model(sites):
    order = sites // 2
    swap = per_swap_word(sites)
    shape_masses = {
        r: multinomial(r) * swap[r[1] + r[3]] * swap[r[2] + r[3]]
        for r in compositions(sites, 4) if swap[r[1] + r[3]] and swap[r[2] + r[3]]
    }
    if sum(shape_masses.values()) != 1 or any(mass < 0 for mass in shape_masses.values()):
        raise ValueError("Invalid pair-swap law")
    shapes = {r: i for i, r in enumerate(shape_masses)}
    samples = list(compositions(order, len(OUTCOMES)))
    moments = {sample: len(shapes) + i for i, sample in enumerate(samples)}
    targets = list(shape_masses.values()) + [
        Fraction(
            comb(sites, order) * multinomial(sample)
            * prod(outcome[2] ** exponent for outcome, exponent in zip(OUTCOMES, sample, strict=True)),
            81**order,
        )
        for sample in samples
    ]

    factorials = [prod(range(1, i + 1)) for i in range(sites + 1)]
    powers = [[tuple(x**i for i in range(sites + 1)) for x in row]
              for row in twice_matrix_coefficients()]
    cells, caps, groups = [], [], defaultdict(list)
    for count in compositions(sites, len(OUTCOMES)):
        if collapse(count, 1) not in shapes:
            continue
        nonzero = [(j, k) for j, k in enumerate(count) if k]
        projector = sum(prod(row[j][k] for j, k in nonzero) for row in powers)
        if projector < 0 or projector > 24 * 2**sites:
            raise ValueError("Out-of-range projection weight")
        if not projector:
            continue
        irreps = collapse(count, 0)
        cap = Fraction(
            projector * prod(factorials[value] for value in irreps),
            24 * 2**sites * prod(factorials[value] for value in count),
        )
        groups[irreps].append(len(cells))
        cells.append(count)
        caps.append(cap)
    return Model(order, cells, shapes, moments, targets, caps, groups)


def verify_weights(model, masses):
    remaining = model.targets.copy()
    irrep_masses = defaultdict(Fraction)
    indices = {count: i for i, count in enumerate(model.cells)}
    for count, mass in masses.items():
        if mass < 0 or count not in indices:
            raise ValueError("Invalid probability cell")
        irrep_masses[collapse(count, 0)] += mass
        for row, coefficient in model.equalities(count):
            remaining[row] -= coefficient * mass
    if any(remaining):
        raise ValueError("Recovered probabilities fail an exact marginal equation")
    for count, mass in masses.items():
        if mass > model.caps[indices[count]] * irrep_masses[collapse(count, 0)]:
            raise ValueError("Recovered probabilities violate a projection bound")


def exact_basis(model, certificate):
    cap_cells = certificate["cap_cells"]
    if len(set(cap_cells)) != len(cap_cells) or any(
        type(i) is not int or not 0 <= i < len(model.cells) or model.caps[i] >= 1
        for i in cap_cells
    ):
        raise ValueError("Invalid cap cell index")
    extra = defaultdict(list)
    for row, cell_index in enumerate(cap_cells, len(model.targets)):
        for col, value in model.cap_row(cell_index):
            extra[model.cells[col]].append((row, value))

    def column(count):
        yield from model.equalities(count)
        yield from extra[count]

    masses = exact_weights(certificate, model.cells, column, model.targets + [Fraction(0)] * len(cap_cells))
    verify_weights(model, masses)
    return len(masses)


def bell_control():
    # Across the two sites the four-copy Bell state is maximally entangled in
    # dimension 81. Matching real outcome projectors has probability rank/81.
    model = build_model(2)
    masses = {}
    for i, outcome in enumerate(OUTCOMES):
        count = tuple(2 if j == i else 0 for j in range(len(OUTCOMES)))
        masses[count] = Fraction(outcome[2], 81)
    verify_weights(model, masses)


def numerical_matrix(model):
    import numpy as np
    from scipy.sparse import csc_matrix, csr_matrix, diags

    indices, values, offsets = array("i"), array("d"), array("i", [0])
    scales = []
    for count in model.cells:
        column = list(model.equalities(count))
        scales.append(float(min(model.targets[row] / value for row, value in column if model.targets[row])))
        for row, value in column:
            indices.append(row)
            values.append(value)
        offsets.append(len(indices))
    eq = csc_matrix((values, indices, offsets), shape=(len(model.targets), len(model.cells)))
    scale_eq = np.array([float(1 / target) if target else 1.0 for target in model.targets])
    scale_col = diags(scales, format="csc")
    eq = diags(scale_eq) @ eq @ scale_col
    zero_targets = np.flatnonzero([not target for target in model.targets])
    if len(zero_targets):
        correction = np.ones(eq.shape[0])
        maxima = np.asarray(abs(eq.tocsr()[zero_targets]).max(axis=1).toarray()).ravel()
        correction[zero_targets] = np.divide(1, maxima, out=np.ones_like(maxima), where=maxima > 0)
        eq = diags(correction) @ eq
        scale_eq *= correction

    indices, values, offsets = array("i"), array("d"), array("i", [0])
    cap_cells = [i for i, cap in enumerate(model.caps) if cap < 1]
    scale_ub = []
    for i in cap_cells:
        row = list(model.cap_row(i))
        scale_ub.append(1 / max(abs(value) * scales[col] for col, value in row))
        for col, value in row:
            indices.append(col)
            values.append(value)
        offsets.append(len(indices))
    ub = csr_matrix((values, indices, offsets), shape=(len(cap_cells), len(model.cells)))
    ub = diags(scale_ub) @ ub @ scale_col
    return eq, ub, cap_cells, scale_eq, scale_ub


def dual_value(model, certificate, *, repair=False):
    equality = [Fraction(value) for value in certificate["equality"]]
    caps = {int(i): Fraction(value) for i, value in certificate["caps"].items()}
    if len(equality) != len(model.targets) or any(
        not 0 <= i < len(model.caps) or model.caps[i] >= 1 or value < 0 for i, value in caps.items()
    ):
        raise ValueError("Invalid dual multipliers")
    cap_weights = defaultdict(Fraction)
    for col, value in caps.items():
        for j, coefficient in model.cap_row(col):
            cap_weights[j] += value * coefficient
    minimum = min(
        cap_weights[j] + sum(equality[row] * coefficient for row, coefficient in model.equalities(count))
        for j, count in enumerate(model.cells)
    )
    if minimum < 0:
        if not repair:
            raise ValueError("A dual column has a negative value")
        for j in range(len(model.shapes)):
            equality[j] -= minimum
        certificate["equality"] = list(map(str, equality))
    value = sum(target * coefficient for target, coefficient in zip(model.targets, equality, strict=True))
    if value >= 0:
        raise ValueError("Rational dual has no strictly negative target")
    return str(value)


def search(model, seconds):
    import numpy as np
    from scipy.linalg import qr
    from scipy.optimize import linprog
    from scipy.sparse import hstack, vstack

    eq, ub, cap_cells, scale_eq, scale_ub = numerical_matrix(model)
    dimensions = {"cells": len(model.cells), "equalities": eq.shape[0], "caps": ub.shape[0]}
    print(json.dumps(dimensions), flush=True)
    options = {"time_limit": seconds, "small_matrix_value": 1e-12, "threads": 1, "disp": True}
    result = linprog(
        np.zeros(len(model.cells)), A_eq=eq, b_eq=np.ones(eq.shape[0]), A_ub=ub,
        b_ub=np.zeros(ub.shape[0]), method="highs-ipm", options=options,
    )
    report = {**dimensions, "status": "inconclusive", "solver_status": int(result.status),
              "solver_message": result.message, "solver_iterations": int(result.nit)}
    print(json.dumps(report), flush=True)
    try:
        if result.success:
            support = np.flatnonzero(result.x > 0)
            active = np.flatnonzero(abs(result.ineqlin.residual) < 1e-8)
            candidates = vstack((eq, ub[active]))[:, support].tocsr()
            nonzero_rows = np.flatnonzero(candidates.getnnz(axis=1))
            if not len(support) or len(support) > len(nonzero_rows):
                raise ValueError("Unexpected active set size")
            _, _, order = qr(candidates[nonzero_rows].toarray().T, mode="economic",
                             pivoting=True, check_finite=False)
            rows = nonzero_rows[order[:len(support)]].tolist()
            used = [cap_cells[active[i - eq.shape[0]]] for i in rows if i >= eq.shape[0]]
            bound_ids = iter(range(eq.shape[0], eq.shape[0] + len(used)))
            certificate = {"support_indices": support.tolist(), "cap_cells": used,
                           "selected_rows": [i if i < eq.shape[0] else next(bound_ids) for i in rows]}
            basis_size = exact_basis(model, certificate)
            return {**report, "status": "exact_feasible", "basis_size": basis_size, "certificate": certificate}
        if result.status == 2:
            dual = linprog(
                np.r_[np.ones(eq.shape[0]), np.zeros(ub.shape[0])],
                A_ub=-hstack((eq.T, ub.T)), b_ub=np.zeros(len(model.cells)),
                bounds=[(-1, 1)] * eq.shape[0] + [(0, 1)] * ub.shape[0],
                method="highs-ipm", options=options,
            )
            if dual.success:
                y, z = np.split(dual.x, [eq.shape[0]])
                denominator = 10**12
                certificate = {
                    "equality": [str(Fraction(round(v * s * denominator), denominator)) for v, s in zip(y, scale_eq)],
                    "caps": {str(i): str(Fraction(round(v * s * denominator), denominator))
                             for i, v, s in zip(cap_cells, z, scale_ub) if v > 0},
                }
                target = dual_value(model, certificate, repair=True)
                return {**report, "status": "exact_infeasible", "dual_target": target, "certificate": certificate}
    except (ValueError, ZeroDivisionError) as error:
        report["exact_recovery_error"] = str(error)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    operation = parser.add_mutually_exclusive_group(required=True)
    operation.add_argument("--control", action="store_true")
    operation.add_argument("--output", type=Path)
    operation.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=float, default=120)
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    bell_control()
    if args.control:
        print("Exact four-copy Bell count law passed")
        return
    model = build_model(11)
    if args.verify:
        saved = json.loads(args.verify.read_text())
        if saved["status"] == "exact_feasible":
            actual = exact_basis(model, saved["certificate"])
            if actual != saved["basis_size"]:
                raise ValueError("Basis size mismatch")
        elif saved["status"] == "exact_infeasible":
            actual = dual_value(model, saved["certificate"])
            if actual != saved["dual_target"]:
                raise ValueError("Dual target mismatch")
        else:
            raise ValueError("No exact certificate to verify")
        print(json.dumps({"verified": saved["status"], "certificate_check": actual}))
        return
    report = search(model, args.seconds)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: value for key, value in report.items() if key != "certificate"}))


if __name__ == "__main__":
    main()
