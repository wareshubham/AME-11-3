"""Check larger-site trivial-isotypic moments of an archived count law."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
import json
from math import comb, lcm
from pathlib import Path

from three_copy_fine_budget import N, exact_weights, model, shape
from three_copy_realignment import multinomial
from three_copy_swap_realignment import per_swap_word


@dataclass(frozen=True)
class Moment:
    ss: int
    aa: int
    swap_shape: tuple | None
    lower: Fraction
    upper: Fraction


@dataclass(frozen=True)
class LinearUpper:
    category: str
    label: tuple
    upper: Fraction = Fraction(0)


def capped_squares(trace, cap):
    whole = trace // cap
    return whole * cap**2 + (trace - whole * cap)**2


def moments(shapes):
    swap = per_swap_word(N)
    rows = []
    for order in range(6, N + 1):
        t = N - order
        d = 3**t
        cap = Fraction(1, d**2)
        for a in range(order + 1):
            s = order - a
            rank = 6**s * 3**a
            trace = sum(comb(t, i) * swap[a + i] for i in range(t + 1))
            parity_rank = d * (d + (-1)**a) // 2
            lower = trace**2 / min(rank, parity_rank) if trace else Fraction(0)
            factor = Fraction(multinomial((s, a, t)), rank)
            rows.append(Moment(s, a, None, factor * lower, factor * capped_squares(trace, cap)))
            for key in shapes:
                ss, aa, sa, aas = key
                if s > ss or a > aa:
                    continue
                left, right = swap[aa + aas], swap[aa + sa]
                if sa or aas:
                    lower = Fraction(0)
                    upper = min(left * right, cap * left, cap * right)
                else:
                    outside_rank = 6**(ss - s) * 3**(aa - a)
                    lower = left**2 / min(rank, outside_rank)
                    upper = capped_squares(left, cap)
                factor = Fraction(multinomial(key) * comb(ss, s) * comb(aa, a), rank)
                rows.append(Moment(s, a, key, factor * lower, factor * upper))
    return rows


def moment_columns(rows):
    group = defaultdict(list)
    for i, row in enumerate(rows):
        group[row.swap_shape].append((i, row.ss, row.aa))

    def column(count):
        ss, aa = count[:2]
        if ss + aa < 6:
            return
        for entries in (group[None], group[shape(count)]):
            for i, s, a in entries:
                if s <= ss and a <= aa:
                    yield i, comb(ss, s) * comb(aa, a)

    return column


def moment_values(weights, rows, column):
    common = lcm(*(weight.denominator for weight in weights.values()))
    totals = [0] * len(rows)
    for count, weight in weights.items():
        mass = int(weight * common)
        for i, coefficient in column(count):
            totals[i] += mass * coefficient
    return [Fraction(value, common) for value in totals]


def violation_report(rows, values):
    failures = {}
    for i, (row, value) in enumerate(zip(rows, values, strict=True)):
        if isinstance(row, LinearUpper):
            if value > row.upper:
                entry = {"row": i, "label": row.label, "value": str(value)}
                if row.upper:
                    entry["bound"] = str(row.upper)
                failures.setdefault(row.category, []).append(entry)
            continue
        if value < row.lower or value > row.upper:
            bound = "lower" if value < row.lower else "upper"
            key = f"{'unconditional' if row.swap_shape is None else 'conditioned'}_{bound}"
            failures.setdefault(key, []).append({
                "row": i, "ss": row.ss, "aa": row.aa, "swap_shape": row.swap_shape,
                "value": str(value), "bound": str(getattr(row, bound)),
            })
    summary = {k: {"count": len(v), "first": v[0]} for k, v in sorted(failures.items())}
    return {**summary, "total": sum(map(len, failures.values()))}


def recover(certificate, data, rows, high_column):
    cells, lower, _, column, targets, residual = data
    selected_bounds = certificate.get("bounds", [])
    if len({i for i, _ in selected_bounds}) != len(selected_bounds):
        raise ValueError("A moment appears twice in the selected bounds")
    fixed = moment_values(lower, rows, high_column)
    augmented_rhs = residual.copy()
    row_map = {}
    for i, side in selected_bounds:
        if (type(i) is not int or not 0 <= i < len(rows) or side not in ("lower", "upper")
                or not hasattr(rows[i], side)):
            raise ValueError("Invalid selected moment bound")
        row_map[i] = len(augmented_rhs)
        augmented_rhs.append(getattr(rows[i], side) - fixed[i])

    def augmented_column(count):
        yield from column(count)
        for i, coefficient in high_column(count):
            if i in row_map:
                yield row_map[i], coefficient

    extra = exact_weights(certificate, cells, augmented_column, augmented_rhs)
    if any(weight < 0 for weight in extra.values()):
        raise ValueError("Exact recovery gives a negative mass")
    weights = {count: lower.get(count, 0) + extra.get(count, 0) for count in lower.keys() | extra.keys()}
    remaining = targets.copy()
    for count, weight in weights.items():
        for i, coefficient in column(count):
            remaining[i] -= weight * coefficient
    if any(remaining) or sum(weights.values()) != 1:
        raise ValueError("Recovered masses fail the original equations")
    values = moment_values(weights, rows, high_column)
    for i, side in selected_bounds:
        if values[i] != getattr(rows[i], side):
            raise ValueError("Recovered masses fail a selected higher-moment equality")
    return weights, values


def search(data, rows, high_column, seconds, *, condition_columns=False, solver_tolerance=1e-9):
    import numpy as np
    from scipy.linalg import qr
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix, diags, vstack

    cells, lower, shapes, column, targets, residual = data
    fixed = moment_values(lower, rows, high_column)
    indices, values, offsets = [], [], [0]
    base = len(targets)
    cell_scales = []
    for count in cells:
        cell_scale = shapes[shape(count)]
        for i, a in column(count):
            indices.append(i)
            values.append(a)
        for i, a in high_column(count):
            indices.append(base + i)
            values.append(a)
            if condition_columns and not isinstance(rows[i], LinearUpper) and rows[i].upper:
                cell_scale = min(cell_scale, rows[i].upper / a)
        cell_scales.append(float(cell_scale))
        offsets.append(len(indices))
    raw = csc_matrix((values, indices, offsets), shape=(base + len(rows), len(cells)))
    raw.sort_indices()
    masses = diags(cell_scales)
    eq_inverse = np.asarray([float(1 / target) for target in targets])
    eq = diags(eq_inverse) @ raw[:base] @ masses
    rhs = np.asarray(residual, dtype=float) * eq_inverse
    linear_rows = [i for i, row in enumerate(rows) if isinstance(row, LinearUpper)]
    bounds = [(i, side) for i, row in enumerate(rows)
              if not isinstance(row, LinearUpper) and row.ss + row.aa < N
              for side in ("upper", "lower") if getattr(row, side)]
    bounds.extend((i, "upper") for i in linear_rows)
    if condition_columns:
        nonzero = raw[base:].getnnz(axis=1)
        bounds = [(i, side) for i, side in bounds if nonzero[i]]
    scaled_rows = (raw[[base + i for i, _ in bounds]] @ masses).tocsr()
    scales = []
    for j, (i, side) in enumerate(bounds):
        if isinstance(rows[i], LinearUpper):
            # Exact rows stay integral. Scale their floating copy by the largest term.
            maximum = max(map(abs, scaled_rows.data[scaled_rows.indptr[j]:scaled_rows.indptr[j + 1]]), default=1.0)
            scales.append(1 / maximum)
        else:
            scales.append(float(Fraction(1 if side == "upper" else -1,
                                         rows[i].upper if condition_columns else getattr(rows[i], side))))
    inequalities = diags(scales) @ scaled_rows
    inequality_rhs = [float(getattr(rows[i], side) - fixed[i]) * scale
                      for (i, side), scale in zip(bounds, scales, strict=True)]
    options = {"time_limit": seconds, "primal_feasibility_tolerance": solver_tolerance,
               "dual_feasibility_tolerance": solver_tolerance}
    if condition_columns:
        options.update(small_matrix_value=1e-12, disp=True)
    result = linprog(
        np.zeros(len(cells)), A_eq=eq, b_eq=rhs, A_ub=inequalities, b_ub=inequality_rhs,
        bounds=(0, None), method="highs-ipm",
        options=options,
    )
    report = {"solver_status": int(result.status), "solver_message": result.message,
              "solver_iterations": int(result.nit), "solver_inequalities": len(bounds)}
    print(json.dumps(report, sort_keys=True), flush=True)
    if not result.success:
        return None, report
    support = np.flatnonzero(result.x > 0)
    active = [j for j, value in enumerate(result.ineqlin.residual) if abs(value) < 1e-9]
    selected = [bounds[j] for j in active]
    candidates = vstack([eq, inequalities[active]], format="csc")[:, support]
    if not len(support) or len(support) > candidates.shape[0]:
        return None, {**report, "exact_recovery_error": "Unexpected support size"}
    _, _, permutation = qr(candidates.toarray().T, pivoting=True, mode="economic", check_finite=False)
    selected_rows = permutation[:len(support)].tolist()
    used_bounds = [selected[j - base] for j in selected_rows if j >= base]
    bound_rows = iter(range(base, base + len(used_bounds)))
    certificate = {"support_indices": support.tolist(), "bounds": used_bounds,
                   "selected_rows": [j if j < base else next(bound_rows) for j in selected_rows]}
    try:
        _, values = recover(certificate, data, rows, high_column)
    except (ValueError, ZeroDivisionError) as exc:
        return None, {**report, "exact_recovery_error": str(exc)}
    failures = violation_report(rows, values)
    if failures["total"]:
        return None, {**report, "exact_recovery_violations": failures}
    return certificate, {**report, "status": "exact_feasible", "basis_size": len(support),
                         "active_higher_moment_equations": len(used_bounds)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("prior_law", type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=float, default=165)
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")

    data = model(args.witness)
    _, lower, shapes, _, _, _ = data
    rows = moments(shapes)
    high_column = moment_columns(rows)
    prior = json.loads(args.prior_law.read_text())["certificate"]
    _, values = recover(prior, data, rows, high_column)
    failures = violation_report(rows, values)
    fixed = moment_values(lower, rows, high_column)
    summary = {
        "witness_sha256": sha256(args.witness.read_bytes()).hexdigest(),
        "prior_law_sha256": sha256(args.prior_law.read_bytes()).hexdigest(),
        "unconditional_moments": sum(row.swap_shape is None for row in rows),
        "conditioned_moments": sum(row.swap_shape is not None for row in rows),
        "prior_law_violations": failures,
    }
    if args.verify:
        saved = json.loads(args.verify.read_text())
        summary = json.loads(json.dumps(summary))
        if any(saved[k] != v for k, v in summary.items()):
            raise ValueError("The archived audit does not match")
        if saved["status"] == "exact_feasible":
            _, verified = recover(saved["certificate"], data, rows, high_column)
            if violation_report(rows, verified)["total"]:
                raise ValueError("The replacement law violates a higher-moment bound")
        elif saved["status"] == "exact_infeasible_for_archived_witness":
            i = saved["certificate"]["upper_row"]
            if fixed[i] <= rows[i].upper:
                raise ValueError("The exact upper-bound violation does not replay")
        elif saved["status"] != "inconclusive":
            raise ValueError("Unknown recorded status")
        print(json.dumps({**summary, "status": saved["status"], "audit_verified": True}, sort_keys=True))
        return

    print(json.dumps(summary, sort_keys=True), flush=True)
    bad = next((i for i, (row, value) in enumerate(zip(rows, fixed, strict=True)) if value > row.upper), None)
    if bad is not None:
        certificate = {"upper_row": bad}
        report = {"status": "exact_infeasible_for_archived_witness",
                  "forced_moment": str(fixed[bad]), "upper_bound": str(rows[bad].upper)}
    elif not failures["total"]:
        certificate, report = prior, {"status": "exact_feasible", "reused_prior_law": True}
    else:
        certificate, report = search(data, rows, high_column, args.seconds)
    saved = {**summary, "status": "inconclusive", **report, "certificate": certificate}
    args.output.write_text(json.dumps(saved, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in saved.items() if k != "certificate"}, sort_keys=True))


if __name__ == "__main__":
    main()
