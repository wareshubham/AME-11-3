"""Replay and strengthen the four-copy paired-swap count law."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
import json
from math import comb, lcm
from pathlib import Path
from typing import NamedTuple

from four_copy_paired_swaps import (
    OUTCOMES, build_model, collapse, exact_weights, multinomial, numerical_matrix,
    per_swap_word, verify_weights,
)


class Row(NamedTuple):
    family: str
    label: tuple
    coefficients: dict
    rhs: Q


@cache
def matrix_entry(n, k, a, b, intersection):
    shape = n - a - b + intersection, a - intersection, b - intersection, intersection
    return (k, shape), Q(1, multinomial(shape) * comb(shape[0], k))


def rows(n, order, overlap_cap):
    swap = per_swap_word(n)
    shapes = sign_shapes(n, swap)
    equalities, bounds, blocks = [], [], []
    moments = [Q(3, 4)**k * sum(Q(comb(k, j), 3**min(j, n - j)) for j in range(k + 1))
               for k in range(n + 1)]
    for k in range(1, n + 1):
        remaining = n - k
        sizes = [a for a in range(0, remaining + 1, 2) if swap[a]]
        for r in shapes:
            if r[0] >= k and r[1] < r[2]:
                transposed = r[0], r[2], r[1], r[3]
                equalities.append(Row("transpose", (k, r), {(k, r): Q(1), (k, transposed): Q(-1)}, Q(0)))
        if k <= order:
            even_words = [b for b in range(2**remaining) if b.bit_count() in sizes]
            for a in sizes:
                a_mask = (1 << a) - 1
                for t in range(order - k + 1):
                    for overlap in range(max(0, a + t - remaining), min(a, t) + 1):
                        t_mask = ((1 << overlap) - 1) | (((1 << (t - overlap)) - 1) << a)
                        counts = Counter((b.bit_count(), (a_mask & b).bit_count()) for b in even_words
                                         if (t_mask & b).bit_count() % 2 == 0)
                        coeff = {}
                        for (b, intersection), count in counts.items():
                            key, scale = matrix_entry(n, k, a, b, intersection)
                            coeff[key] = count * scale
                        rhs = Q(5, 18)**k * swap[a] * (1 + Q(1, 3**t)) / 2
                        equalities.append(Row("conditional", (k, a, t, overlap), coeff, rhs))

        cap = min(Q(1, 3**min(k, n-k)), 3**(n-k) * overlap_cap)
        if k > order:
            for a in sizes:
                coeff = {}
                for b in sizes:
                    for intersection in range(max(0, a+b-remaining), min(a, b)+1):
                        key, scale = matrix_entry(n, k, a, b, intersection)
                        coeff[key] = comb(a, intersection) * comb(remaining-a, b-intersection) * scale
                bounds.append(Row("row_cap", (k, a), coeff, Q(5, 2)**k * cap**2 * swap[a]))
            factor = Q(15, 81)**k
            maximum = 3**k * cap
            low_atom = (maximum - moments[k]) / (maximum - 1)
            high_weight = (1 - low_atom) / (maximum - low_atom)
            fourth_upper = (1-high_weight) * low_atom**4 + high_weight * maximum**4
            marginal = {(k, r): Q(1, comb(n, k)) for r in shapes if r[0] >= k}
            bounds.append(Row("moment_lower", (k,), {key: -v for key, v in marginal.items()},
                              -factor * moments[k]**3))
            bounds.append(Row("moment_upper", (k,), marginal, factor * fourth_upper))
            martingale = {key: -value / factor for key, value in marginal.items()}
            for r in shapes:
                if r[0] >= k-1:
                    martingale[k-1, r] = Q(81, 15)**(k-1) / comb(n, k-1)
            bounds.append(Row("martingale", (k,), martingale, -(moments[k]-moments[k-1])**2))

        for j in range(remaining // 2 + 1):
            eligible = [a for a in sizes if j <= min(a, remaining-a)]
            if not eligible:
                continue
            matrix = []
            for a in eligible:
                line = []
                weight_a = 2**j * comb(remaining - 2*j, a-j)
                for b in eligible:
                    coeff = defaultdict(Q)
                    weight_b = 2**j * comb(remaining - 2*j, b-j)
                    unpaired = remaining - 2*j
                    for c in range(j+1):
                        for d in range(max(0, a+b-2*j-unpaired), min(a-j, b-j)+1):
                            multiplicity = ((-1)**(j-c) * 2**j * comb(j, c) * comb(unpaired, a-j)
                                            * comb(a-j, d) * comb(unpaired-a+j, b-j-d))
                            key, scale = matrix_entry(n, k, a, b, c+d)
                            coeff[key] += scale * multiplicity / (weight_a * weight_b)
                    rhs = Q(5, 12)**k * swap[a] * swap[b] if j == 0 else Q(0)
                    line.append(Row("covariance", (k, j, a, b), dict(coeff), rhs))
                matrix.append(line)
            blocks.append(((k, j), matrix))
    return equalities, bounds, blocks


def sign_shapes(n, swap):
    from three_copy_fine_budget import compositions
    return tuple(r for r in compositions(n, 4) if swap[r[1]+r[3]] and swap[r[2]+r[3]])


def postselection_terms(count):
    sign = collapse(count, 1)
    for k in range(1, count[0]+1):
        yield (k, sign), comb(count[0], k)


def features(masses, *, terms=postselection_terms):
    values = defaultdict(Q)
    for count, mass in masses.items():
        if mass:
            for key, coefficient in terms(count):
                values[key] += coefficient * mass
    return values


def evaluate(row, values):
    return sum(coefficient * values[key] for key, coefficient in row.coefficients.items())


def covariance_cut(label, block, direction):
    coeff, rhs = defaultdict(Q), Q(0)
    for i, x in enumerate(direction):
        for j, y in enumerate(direction):
            if x and y:
                entry = block[i][j]
                rhs -= x * y * entry.rhs
                for key, value in entry.coefficients.items():
                    coeff[key] -= x * y * value
    return Row("covariance_cut", (*label, *direction), dict(coeff), rhs)


def negative_direction(block, values):
    """Exact Schur complements, keeping a direction in the original coordinates."""
    matrix = [[evaluate(row, values) - row.rhs for row in line] for line in block]
    for i in range(len(block)):
        for j in range(i):
            matrix[i][j] = matrix[j][i] = (matrix[i][j] + matrix[j][i]) / 2
    vectors = [[Q(i == j) for j in range(len(block))] for i in range(len(block))]
    for k in range(len(block)):
        diagonal = matrix[k][k]
        if diagonal < 0:
            return vectors[k]
        if diagonal == 0:
            for i in range(k+1, len(block)):
                entry = matrix[k][i]
                if entry:
                    return [(matrix[i][i] + abs(matrix[i][i]) + 1) * a - entry * b
                            for a, b in zip(vectors[k], vectors[i], strict=True)]
            continue
        for i in range(k+1, len(block)):
            ratio = matrix[k][i] / diagonal
            if ratio:
                vectors[i] = [a-ratio*b for a, b in zip(vectors[i], vectors[k], strict=True)]
                for j in range(k+1, len(block)):
                    matrix[i][j] -= ratio * matrix[k][j]
    return None


def audit(masses, equalities, bounds, blocks, *, terms=postselection_terms):
    values = features(masses, terms=terms)
    report = Counter()
    for row in equalities:
        if evaluate(row, values) != row.rhs:
            report[row.family] += 1
    for row in bounds:
        if evaluate(row, values) > row.rhs:
            report[row.family] += 1
    failed_blocks = [label for label, block in blocks if negative_direction(block, values) is not None]
    return {"linear": dict(report), "covariance": failed_blocks}


def controls():
    model = build_model(2)
    masses = {tuple(2 if i == j else 0 for i in range(9)): Q(outcome[2], 81)
              for j, outcome in enumerate(OUTCOMES)}
    verify_weights(model, masses)
    equalities, bounds, blocks = rows(2, 1, Q(1, 3))
    report = audit(masses, equalities, bounds, blocks)
    if report != {"linear": {}, "covariance": []}:
        raise ValueError(f"Exact Bell control fails: {report}")
    return model, masses


def recover(model, certificate, equalities, bounds, *, terms=postselection_terms):
    selected = certificate["selected_active_bounds"]
    if len(set(selected)) != len(selected) or any(type(i) is not int or not 0 <= i < len(bounds)
                                                 for i in selected):
        raise ValueError("Invalid active bound index")
    post_rows = prepare_rows([*equalities, *(bounds[i] for i in selected)])
    base_rows = len(model.targets)
    post_coeffs = defaultdict(list)
    targets = model.targets.copy()
    for row_id, (coeff, rhs) in enumerate(post_rows, base_rows):
        targets.append(rhs)
        for key, value in coeff.items():
            post_coeffs[key].append((row_id, value))
    for cell in certificate["cap_cells"]:
        cap = model.caps[cell]
        if cap >= 1:
            raise ValueError("Unexpected active projection cap")
        for i, value in model.cap_row(cell):
            post_coeffs[model.cells[i]].append((len(targets), value))
        targets.append(Q(0))

    def column(count):
        yield from model.equalities(count)
        yield from post_coeffs[count]
        totals = Counter()
        for key, coefficient in terms(count):
            for row, value in post_coeffs.get(key, ()):
                totals[row] += coefficient * value
        yield from totals.items()

    weights = exact_weights(certificate, model.cells, column, targets)
    verify_weights(model, weights)
    return weights


def prepare_rows(rows):
    integer_rows = []
    for row in rows:
        denominator = lcm(row.rhs.denominator, *(v.denominator for v in row.coefficients.values()))
        integer_rows.append(({key: int(v*denominator) for key, v in row.coefficients.items() if v},
                             int(row.rhs*denominator)))
    return integer_rows


def exact_equation_basis(model, equalities, terms):
    """Select original independent equations, including their right-hand sides."""
    from flint import fmpq_mat

    extras = prepare_rows(equalities)
    width = len(model.targets) + len(extras)
    transposed = []
    for count in model.cells:
        column = [0] * len(model.targets)
        for row, coefficient in model.equalities(count):
            column[row] += coefficient
        feature = dict(terms(count))
        transposed.extend(column)
        transposed.extend(sum(weight * feature.get(key, 0) for key, weight in row.items())
                          for row, _ in extras)
    transposed.extend(map(str, model.targets))
    transposed.extend(right for _, right in extras)
    reduced, rank = fmpq_mat(len(model.cells) + 1, width, transposed).rref()
    selected = []
    start = 0
    for i in range(rank):
        pivot = next(j for j in range(start, width) if reduced[i, j])
        selected.append(pivot)
        start = pivot + 1
    return selected


def feature_matrix(model, scales, *, terms=postselection_terms):
    from scipy.sparse import coo_matrix

    keys, values, rows, cols = {}, [], [], []
    for j, count in enumerate(model.cells):
        for key, coefficient in terms(count):
            rows.append(keys.setdefault(key, len(keys)))
            cols.append(j)
            values.append(coefficient * scales[j])
    return keys, coo_matrix((values, (rows, cols)), shape=(len(keys), len(model.cells))).tocsr()


def float_rows(rows, keys, feature):
    import numpy as np
    from scipy.sparse import coo_matrix, csr_matrix, diags

    if not rows:
        return csr_matrix((0, feature.shape[1])), np.empty(0), np.empty(0)

    ii, jj, vv = [], [], []
    for i, row in enumerate(rows):
        for key, value in row.coefficients.items():
            if key in keys and value:
                ii.append(i)
                jj.append(keys[key])
                vv.append(float(value))
    matrix = (coo_matrix((vv, (ii, jj)), shape=(len(rows), len(keys))).tocsr() @ feature).tocsr()
    rhs = np.array([float(row.rhs) for row in rows])
    scale = np.maximum(abs(rhs), np.asarray(abs(matrix).max(axis=1).toarray()).ravel())
    conditional = [i for i, row in enumerate(rows) if row.family == "conditional"]
    scale[conditional] = rhs[conditional]
    scale[scale == 0] = 1
    return diags(1 / scale) @ matrix, rhs / scale, 1 / scale


def scaled_matrices(model, equalities, bounds, *, terms=postselection_terms):
    import numpy as np
    from scipy.sparse import diags, vstack

    eq0, ub0, caps, eq_scale, cap_scale = numerical_matrix(model)
    column_scales = eq0[:len(model.shapes)].T @ np.asarray(model.targets[:len(model.shapes)], dtype=float)
    keys, feature = feature_matrix(model, column_scales, terms=terms)

    # Each conditional row is a nonnegative probability sum. Normalize it by
    # its target and then bound each column by its tightest such target.
    conditional = [row for row in equalities if row.family == "conditional"]
    if conditional:
        matrix, _, _ = float_rows(conditional, keys, feature)
        maxima = np.asarray(matrix.max(axis=0).toarray()).ravel()
        reduction = diags(1 / np.maximum(1, maxima))
        eq0 = eq0 @ reduction
        ub0 = ub0 @ reduction
        feature = feature @ reduction
        if ub0.shape[0]:
            cap_maxima = np.asarray(abs(ub0).max(axis=1).toarray()).ravel()
            cap_maxima[cap_maxima == 0] = 1
            ub0 = diags(1 / cap_maxima) @ ub0
            cap_scale = np.asarray(cap_scale) / cap_maxima

    eq1, rhs1, scale1 = float_rows(equalities, keys, feature)
    ub1, cap_rhs, scale2 = float_rows(bounds, keys, feature)
    eq, ub = vstack((eq0, eq1)).tocsr(), vstack((ub0, ub1)).tocsr()
    b_eq = np.r_[[float(bool(value)) for value in model.targets], rhs1]
    b_ub = np.r_[np.zeros(ub0.shape[0]), cap_rhs]
    return eq, ub, b_eq, b_ub, caps, np.r_[eq_scale, scale1], np.r_[cap_scale, scale2]


def scaling_control(model, masses):
    import numpy as np

    equalities, bounds, blocks = rows(2, 1, Q(1, 3))
    bounds = make_bounds(bounds, blocks, initial_cuts(blocks))
    eq, ub, b_eq, b_ub, *_ = scaled_matrices(model, equalities, bounds)
    target = np.asarray(model.targets[:len(model.shapes)], dtype=float)
    units = eq[:len(target)].T @ target
    scaled_law = np.asarray([float(masses.get(cell, 0)) for cell in model.cells]) / units
    if max(abs(eq @ scaled_law - b_eq)) > 1e-12 or max(ub @ scaled_law - b_ub, default=0) > 1e-12:
        raise ValueError("Numerical rescaling changed the Bell law constraints")
    rare = Row("conditional", (), {(1, (2, 0, 0, 0)): Q(1)}, Q(1, 10**12))
    eq, _, target, *_ = scaled_matrices(model, [*equalities, rare], bounds)
    if target[-1] != 1 or abs(float(eq[-1:, :].max()) - 1) > 1e-12:
        raise ValueError("A rare conditional event was not normalized to unit scale")


def exact_dual(model, equalities, bounds, certificate, *, repair=False, terms=postselection_terms):
    y = [Q(value) for value in certificate["equalities"]]
    z = [Q(value) for value in certificate["bounds"]]
    cap_weights = {int(i): Q(value) for i, value in certificate["caps"].items()}
    if len(y) != len(model.targets) + len(equalities) or len(z) != len(bounds):
        raise ValueError("Wrong dual shape")
    if any(v < 0 for v in (*z, *cap_weights.values())) or any(
        not 0 <= i < len(model.caps) or model.caps[i] >= 1 for i in cap_weights
    ):
        raise ValueError("Wrong dual signs or cap indices")
    feature_weights, cells = defaultdict(Q), defaultdict(Q)
    for row, weight in zip([*equalities, *bounds], y[len(model.targets):]+z, strict=True):
        if weight:
            for key, coefficient in row.coefficients.items():
                feature_weights[key] += coefficient * weight
    for cap_index, weight in cap_weights.items():
        if weight:
            for cell, coefficient in model.cap_row(cap_index):
                cells[cell] += coefficient * weight
    minimum = min(cells[j] + sum(y[row] * v for row, v in model.equalities(count))
                  + sum(feature_weights.get(key, 0) * coefficient for key, coefficient in terms(count))
                  for j, count in enumerate(model.cells))
    if minimum < 0:
        if not repair:
            raise ValueError("Negative exact dual column")
        for i in range(len(model.shapes)):
            y[i] -= minimum
        certificate["equalities"] = list(map(str, y))
    targets = model.targets + [row.rhs for row in equalities + bounds]
    value = sum(target * weight for target, weight in zip(targets, y+z, strict=True))
    if value >= 0:
        raise ValueError("Nonnegative exact dual target")
    return str(value)


def grouped_program(model, equalities, eq, ub, b_eq, b_ub, terms, group_key):
    """Keep shared postselection features on aggregate mass columns."""
    import numpy as np
    from flint import fmpq_mat
    from scipy.sparse import bmat, coo_matrix, eye

    groups, members, dictionaries = {}, [], []
    where = []
    for column, count in enumerate(model.cells):
        key = group_key(count)
        feature = dict(terms(count))
        if key not in groups:
            groups[key] = len(members)
            members.append([])
            dictionaries.append(feature)
        index = groups[key]
        if dictionaries[index] != feature:
            raise ValueError("An aggregate class contains different exact feature columns")
        members[index].append(column)
        where.append(index)

    # Select an exact row basis of the additional equations in the smaller
    # aggregate coordinates. Include the right-hand side in the rank test.
    integer_rows = prepare_rows(equalities)
    transposed = [
        sum(weight * feature.get(key, 0) for key, weight in row.items())
        for feature in dictionaries for row, _ in integer_rows
    ] + [right for _, right in integer_rows]
    reduced, rank = fmpq_mat(len(dictionaries)+1, len(integer_rows), transposed).rref()
    chosen = []
    start = 0
    for i in range(rank):
        index = next(j for j in range(start, len(integer_rows)) if reduced[i, j])
        chosen.append(index)
        start = index + 1

    base = len(model.targets)
    caps = sum(cap < 1 for cap in model.caps)
    detail_columns = len(model.cells)
    units = eq[:len(model.shapes)].T @ np.asarray(model.targets[:len(model.shapes)], dtype=float)
    representatives = [max(group, key=units.__getitem__) for group in members]
    where = np.asarray(where)
    relative = units / units[representatives][where]
    links = coo_matrix((relative, (where, np.arange(detail_columns))),
                       shape=(len(members), detail_columns)).tocsr()

    retained = [*range(base), *(base + i for i in chosen)]
    extra = eq[retained[base:]][:, representatives]
    numeric_eq = bmat(((eq[:base], None), (None, extra), (links, -eye(len(members)))), format="csr")
    numeric_ub = bmat(((ub[:caps], None), (None, ub[caps:][:, representatives])), format="csr")
    numeric_rhs = np.r_[b_eq[retained], np.zeros(len(members))]
    stats = {"aggregate_columns": len(members), "exact_independent_feature_rows": rank,
             "projected_nonzeros": int(eq.nnz + ub.nnz),
             "aggregate_nonzeros": int(numeric_eq.nnz + numeric_ub.nnz)}
    return numeric_eq, numeric_ub, numeric_rhs, b_ub, retained, stats


def find_law(model, equalities, bounds, seconds, *, terms=postselection_terms, group_key=None,
             method="highs-ipm", tolerance=1e-9, equality_rows=None):
    import numpy as np
    from scipy.linalg import qr
    from scipy.optimize import linprog
    from scipy.sparse import hstack, vstack

    eq, ub, b_eq, b_ub, caps, eq_scale, ub_scale = scaled_matrices(model, equalities, bounds, terms=terms)
    numeric_eq, numeric_ub, rhs_eq, rhs_ub, retained = eq, ub, b_eq, b_ub, list(range(eq.shape[0]))
    stats = {}
    if equality_rows is not None:
        if group_key is not None:
            raise ValueError("An explicit equation basis requires the nonlinked formulation")
        retained = equality_rows
        numeric_eq, rhs_eq = eq[retained], b_eq[retained]
        stats.update(exact_equation_rank=len(retained), full_equation_rows=eq.shape[0])
    if group_key is not None:
        numeric_eq, numeric_ub, rhs_eq, rhs_ub, retained, stats = grouped_program(
            model, equalities, eq, ub, b_eq, b_ub, terms, group_key
        )
        print(json.dumps(stats), flush=True)
    options = {"time_limit": seconds, "small_matrix_value": 1e-12, "threads": 1, "disp": True,
               "primal_feasibility_tolerance": tolerance, "dual_feasibility_tolerance": tolerance}
    fit = linprog(np.zeros(numeric_eq.shape[1]), A_eq=numeric_eq, b_eq=rhs_eq, A_ub=numeric_ub, b_ub=rhs_ub,
                  bounds=(0, None), method=method, options=options)
    report = {"solver_status": int(fit.status), "solver_message": fit.message, **stats}
    try:
        if fit.success:
            report["max_scaled_equality_residual"] = float(max(abs(fit.eqlin.residual), default=0))
            support = np.flatnonzero(fit.x[:len(model.cells)] > 0)
            active = np.flatnonzero(abs(fit.ineqlin.residual) < 1e-8)
            candidates = vstack((eq, ub[active]))[:, support].tocsr()
            nonempty = np.flatnonzero(candidates.getnnz(axis=1))
            if not len(support) or len(support) > len(nonempty):
                raise ValueError("Unexpected basis size")
            _, _, order = qr(candidates[nonempty].toarray().T, mode="economic", pivoting=True)
            chosen = nonempty[order[:len(support)]].tolist()
            inequality_ids = [int(active[i-eq.shape[0]]) for i in chosen if i >= eq.shape[0]]
            cap_cells = [caps[i] for i in inequality_ids if i < len(caps)]
            selected = [i-len(caps) for i in inequality_ids if i >= len(caps)]
            row_map = {i: eq.shape[0]+j for j, i in enumerate(
                [i for i in inequality_ids if i >= len(caps)] + [i for i in inequality_ids if i < len(caps)]
            )}
            certificate = {"support_indices": support.tolist(), "selected_active_bounds": selected,
                           "cap_cells": cap_cells, "selected_rows": [
                               i if i < eq.shape[0] else row_map[int(active[i-eq.shape[0]])] for i in chosen
                           ]}
            report["attempted_basis"] = certificate
            return certificate, recover(model, certificate, equalities, bounds, terms=terms), report
        if fit.status == 2:
            dual = linprog(np.r_[rhs_eq, rhs_ub], A_ub=-hstack((numeric_eq.T, numeric_ub.T)),
                           b_ub=np.zeros(numeric_eq.shape[1]),
                           bounds=[(-1, 1)] * len(rhs_eq) + [(0, 1)] * len(rhs_ub),
                           method=method, options=options)
            if dual.success:
                physical, z = np.split(dual.x, [len(rhs_eq)])
                y = np.zeros(len(b_eq))
                y[retained] = physical[:len(retained)]

                def rational(value):
                    return str(Q(round(value * 10**14), 10**14))

                zcaps, zremaining = np.split(z, [len(caps)])
                certificate = {"equalities": [rational(v*s) for v, s in zip(y, eq_scale)],
                               "caps": {str(i): rational(v*s)
                                        for i, v, s in zip(caps, zcaps, ub_scale[:len(caps)]) if v > 0},
                               "bounds": [rational(v*s) for v, s in zip(zremaining, ub_scale[len(caps):])]}
                report["dual_target"] = exact_dual(model, equalities, bounds, certificate, repair=True,
                                                 terms=terms)
                return certificate, None, report
    except (ValueError, ZeroDivisionError) as error:
        report["exact_recovery_error"] = str(error)
    return None, None, report


def initial_cuts(blocks):
    return [(label, tuple(int(i == j) for i in range(len(block))))
            for label, block in blocks for j in range(len(block))]


def make_bounds(bounds, blocks, cuts):
    lookup = dict(blocks)
    return bounds + [covariance_cut(tuple(label), lookup[tuple(label)], direction)
                     for label, direction in cuts]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--control", action="store_true")
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--prior", type=Path)
    parser.add_argument("--seconds", type=float, default=120)
    parser.add_argument("--rounds", type=int, default=3)
    args = parser.parse_args()
    control_model, control_masses = controls()
    if args.control:
        scaling_control(control_model, control_masses)
        print("Exact Bell postselection and numerical row-scaling controls passed")
        return
    if args.seconds <= 0 or args.rounds <= 0:
        parser.error("budgets must be positive")
    model = build_model(11)
    eq, ub, blocks = rows(11, 5, Q(1, 729))
    if args.verify:
        report = json.loads(args.verify.read_text())
        if report["status"] == "inconclusive":
            raise ValueError("An inconclusive run has no final certificate")
        bounds = make_bounds(ub, blocks, report["cuts"])
        if report["status"] == "exact_infeasible":
            if exact_dual(model, eq, bounds, report["certificate"]) != report["dual_target"]:
                raise ValueError("Dual target mismatch")
        else:
            masses = recover(model, report["certificate"], eq, bounds)
            check = json.loads(json.dumps(audit(masses, eq, bounds, blocks)))
            if check != report["final_audit"]:
                raise ValueError("Archived audit does not match the replay")
        print(json.dumps({"verified": report["status"]}))
        return
    if args.prior is None:
        parser.error("--prior is required with --output")
    prior = json.loads(args.prior.read_text())["certificate"]
    prior["selected_active_bounds"] = []
    prior_law = recover(model, prior, [], [])
    report = {"prior_audit": audit(prior_law, eq, ub, blocks), "new_equalities": len(eq),
              "new_scalar_bounds": len(ub), "covariance_blocks": len(blocks), "rounds": []}
    print(json.dumps(report), flush=True)
    cuts = initial_cuts(blocks)
    report["status"] = "inconclusive"
    for _ in range(args.rounds):
        bounds = make_bounds(ub, blocks, cuts)
        certificate, weights, info = find_law(model, eq, bounds, args.seconds)
        report["rounds"].append(info)
        if weights is None:
            if certificate is not None:
                report.update(status="exact_infeasible", certificate=certificate, dual_target=info["dual_target"])
            break
        check = audit(weights, eq, bounds, blocks)
        if check["linear"]:
            values = features(weights)
            gaps = [(row.label, evaluate(row, values) - row.rhs) for row in eq]
            info["exact_linear_failures"] = check["linear"]
            info["failed_equality_labels"] = [label for label, gap in gaps if gap]
            info["max_exact_equality_gap_rounded"] = float(max(abs(gap) for _, gap in gaps))
            info["attempted_cuts"] = cuts.copy()
            break
        info.pop("attempted_basis", None)
        report.update(status="exact_feasible" if not any(check.values()) else "exact_linear_feasible",
                      final_audit=check, certificate=certificate)
        report["cuts"] = cuts.copy()
        print(json.dumps({"round_audit": check, "basis": len(weights)}), flush=True)
        if not check["covariance"]:
            break
        values = features(weights)
        for label, block in blocks:
            direction = negative_direction(block, values)
            if direction is not None:
                scale = max(map(abs, direction))
                for mesh in (10**5, 10**9, 10**13):
                    simple = tuple(round(v * mesh / scale) for v in direction)
                    trial = covariance_cut(label, block, simple)
                    if evaluate(trial, values) > trial.rhs:
                        cuts.append((label, simple))
                        break
        # A final archived basis keeps the cuts of the round that produced it.
    if report["status"] == "exact_infeasible":
        report["cuts"] = cuts
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in report.items() if k not in ("certificate", "cuts")}))


if __name__ == "__main__":
    main()
