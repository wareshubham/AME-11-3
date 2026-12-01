"""Exact overlap inequalities and Gram blocks for the four-copy sector model."""

import argparse
from collections import defaultdict
from fractions import Fraction
import gzip
from itertools import combinations
import json
from math import comb, gcd, lcm
from pathlib import Path
from time import monotonic

from four_copy_conditioned_moments import conditioned_model, signed_subset_count
from four_copy_pair_moments import N, multinomial, save_artifact, swap_probability, verify
from four_copy_projection_caps import (
    equality_matrix, lift_matrix, packed_profiles, rational_solution, recover_face, verify_capped,
)


def overlap_rows(counts):
    """Integer numerators and positive rational denominators of O_{m,a}."""
    entries = defaultdict(dict)
    for i, (n, m) in enumerate(counts):
        pp, _, _, mm = m
        plus = [signed_subset_count(pp, n[1], a) for a in range(pp + 1)]
        minus = [signed_subset_count(mm, n[8], b) for b in range(mm + 1)]
        for a, first in enumerate(plus):
            for b, second in enumerate(minus):
                row = entries[m, a, b]
                if first and second:
                    row[i] = first * second
    probabilities = [swap_probability(i) for i in range(N + 1)]
    return {
        (m, a, b): (row, comb(m[0], a) * comb(m[3], b) * multinomial(m)
                    * probabilities[m[1] + m[3]] * probabilities[m[2] + m[3]])
        for (m, a, b), row in entries.items()
    }


def integral_inequality(overlaps, terms, bound=Fraction(0)):
    """Clear denominators while preserving a rational lower bound."""
    factors = [(key, Fraction(c) / overlaps[key][1]) for key, c in terms.items() if c]
    denom = lcm(*(c.denominator for _, c in factors))
    row = defaultdict(int)
    for key, c in factors:
        scale = int(c * denom)
        for i, value in overlaps[key][0].items():
            row[i] += scale * value
    common = gcd(*row.values()) or 1
    return {i: v // common for i, v in row.items() if v}, bound * denom / common


def overlap_inequalities(overlaps, distances=True):
    rows = []
    for (m, a, b), (row, denom) in sorted(overlaps.items()):
        pp, pm, mp, mm = m
        if not (a or b):
            continue  # The pair probabilities fix the empty-set overlap to one.
        if pm == 0 and mp == 0:
            rank = min(6**a * 3**b, 6**(pp-a) * 3**(mm-b))
            rows.append((row, denom / rank))
        else:
            rows.append((row, Fraction(0)))
            if not distances:
                continue
            first, second = mp + mm, pm + mm
            terms = defaultdict(int, {(m, a, b): -2})
            terms[(N - first, 0, 0, first), a, b] += 1
            terms[(N - second, 0, 0, second), a, b] += 1
            rows.append(integral_inequality(overlaps, terms))
    return rows


def harmonic_block_terms(plus, minus, degree):
    """Unnormalized matrices in the alternating-pair vectors on each layer."""
    outside = N - plus - minus
    sizes = [i for i in range(degree, outside - degree + 1) if (i + minus) % 2 == 0]
    block = []
    for i in sizes:
        matrix_row = []
        first_count = 2**degree * comb(outside - 2*degree, i - degree)
        for j in sizes:
            terms = defaultdict(int)
            for p in range(degree + 1):
                sign = (-1)**(degree-p) * comb(degree, p)
                for r in range(max(0, j + i - outside), min(i-degree, j-degree) + 1):
                    intersection = p+r
                    m = (N-i-j-minus+intersection, j-intersection, i-intersection, minus+intersection)
                    suffix = comb(i-degree, r) * comb(outside-i-degree, j-degree-r)
                    terms[m, plus, minus] += first_count * sign * suffix
            matrix_row.append({key: value for key, value in terms.items() if value})
        block.append(matrix_row)
    return sizes, block


def all_blocks():
    for plus in range(N + 1):
        for minus in range(N - plus + 1):
            for degree in range((N - plus - minus) // 2 + 1):
                sizes, block = harmonic_block_terms(plus, minus, degree)
                if sizes:
                    yield (plus, minus, degree), sizes, block


def direct_block_check(label, sizes, formula):
    """Expand alternating signs and intersections without using binomial counts."""
    plus, minus, degree = label
    outside = N - plus - minus
    layers = []
    for size in sizes:
        layer = []
        for subset in combinations(range(outside), size):
            mask = sum(1 << r for r in subset)
            sign = 1
            for r in range(degree):
                sign *= ((mask >> (2*r)) & 1) - ((mask >> (2*r+1)) & 1)
            if sign:
                layer.append((mask, sign))
        layers.append(layer)
    for row, i, left in zip(formula, sizes, layers):
        for entry, j, right in zip(row, sizes, layers):
            direct = defaultdict(int)
            for x, sign_x in left:
                for y, sign_y in right:
                    c = (x & y).bit_count()
                    m = (N-i-j-minus+c, j-c, i-c, minus+c)
                    direct[m, plus, minus] += sign_x * sign_y
            if entry != {key: value for key, value in direct.items() if value}:
                raise ValueError(f"Direct Gram block enumeration disagrees at {label}")


def marginal_row_report(values):
    """Compare weighted Gram rows to the spectral bound of the pair marginal."""
    probabilities = [swap_probability(i) for i in range(N + 1)]
    equal_rows = 0
    upper_rows = 0
    exceeded = 0
    first = None
    for plus in range(N + 1):
        for minus in range(N - plus + 1):
            outside = N - plus - minus
            sizes = list(range(minus % 2, outside + 1, 2))
            bound = Fraction(1, 3**(2 * min(plus+minus, outside)))
            for i in sizes:
                total = Fraction(0)
                for j in sizes:
                    for c in range(max(0, i+j-outside), min(i, j) + 1):
                        m = (N-i-j-minus+c, j-c, i-c, minus+c)
                        total += (comb(i, c) * comb(outside-i, j-c)
                                  * probabilities[j+minus] * values[m, plus, minus])
                if plus + minus <= 5:
                    if total != bound:
                        raise ValueError("Weighted Gram row disagrees with five-site factorization")
                    equal_rows += 1
                else:
                    upper_rows += 1
                    if total > bound:
                        exceeded += 1
                        if first is None:
                            first = {"retained_plus_minus": (plus, minus), "outside_negatives": i,
                                     "bound": str(bound), "overlap": float(total)}
    return {"marginal_equal_rows_verified": equal_rows, "marginal_upper_rows_checked": upper_rows,
            "marginal_upper_violations": exceeded, "first_marginal_upper_violation": first}


def is_psd(block):
    """Exact Schur complements, with a zero-pivot row test."""
    b = [row[:] for row in block]
    for k in range(len(b)):
        pivot = b[k][k]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(b[k][j] for j in range(k + 1, len(b))):
                return False
            continue
        for i in range(k + 1, len(b)):
            for j in range(i, len(b)):
                b[i][j] -= b[k][i] * b[k][j] / pivot
    return True


def gram_report(values, overlaps):
    overlaps_evaluated = {key: evaluate(row, values) / denom for key, (row, denom) in overlaps.items()}
    failed = []
    total = 0
    direct = 0
    for label, sizes, block in all_blocks():
        direct_block_check(label, sizes, block)
        direct += 1
        actual = [[sum(c * overlaps_evaluated[k] for k, c in entry.items()) for entry in row]
                  for row in block]
        if actual != [list(row) for row in zip(*actual)]:
            raise ValueError(f"Nonsymmetric Gram block {label}")
        total += 1
        if not is_psd(actual):
            failed.append({"retained_plus_minus_degree": label, "outside_sizes": sizes})
    return {"gram_blocks_checked": total, "direct_block_formula_checks": direct,
            "non_psd_blocks": len(failed), "first_non_psd": failed[0] if failed else None,
            **marginal_row_report(overlaps_evaluated)}


def evaluate(row, values):
    return sum((values.get(i, 0) * c for i, c in row.items()), Fraction(0))


def verify_overlap(certificate, counts, rhs, columns, inequalities):
    report = verify_capped(certificate, counts, rhs, columns)
    values = {int(i): Fraction(w) for i, w in certificate["weights"]}
    if any(evaluate(row, values) < bound for row, bound in inequalities):
        raise ValueError("Exact solution violates an overlap inequality")
    return {**report, "overlap_inequalities_verified": len(inequalities)}


def restart_solver(start):
    """Continue the exact witness's active face with a HiGHS dual-simplex basis."""
    from types import SimpleNamespace
    import numpy as np
    from scipy.linalg import qr
    from scipy.optimize._highspy import _core as high
    from scipy.sparse import vstack

    basis = None

    def run(equality, target, inequalities, upper, limit):
        nonlocal basis
        mat = vstack([equality, inequalities]).tocsc()
        m, n = mat.shape
        status = high.HighsBasisStatus
        if basis is None:
            cols = np.flatnonzero(start > 0)
            rows = np.r_[np.arange(len(target)),
                         len(target) + np.flatnonzero(abs(inequalities @ start - upper) < 1e-8)]
            _, factor, pivots = qr(mat[rows][:, cols].toarray().T, pivoting=True, mode="economic")
            rank = int(np.count_nonzero(abs(factor.diagonal()) > 1e-10))
            if rank != len(cols):
                raise ValueError(f"Witness support has rank {rank}, expected {len(cols)}")
            basis = high.HighsBasis()
            chosen = set(rows[pivots[:rank]])
            positive = set(cols)
            basis.col_status = [status.kBasic if i in positive else status.kLower for i in range(n)]
            basis.row_status = [status.kBasic if i not in chosen else
                                status.kLower if i < len(target) else status.kUpper for i in range(m)]
        else:
            basis.row_status = basis.row_status + [status.kBasic] * (m - len(basis.row_status))
        lp = high.HighsLp()
        lp.num_col_, lp.num_row_ = n, m
        lp.col_cost_, lp.col_lower_, lp.col_upper_ = np.zeros(n), np.zeros(n), np.full(n, np.inf)
        lp.row_lower_ = np.r_[target, np.full(len(upper), -np.inf)]
        lp.row_upper_ = np.r_[target, upper]
        lp.a_matrix_.num_col_, lp.a_matrix_.num_row_ = n, m
        lp.a_matrix_.format_ = high.MatrixFormat.kColwise
        lp.a_matrix_.start_, lp.a_matrix_.index_, lp.a_matrix_.value_ = mat.indptr, mat.indices, mat.data
        solver = high._Highs()
        solver.setOptionValue("output_flag", False)
        solver.setOptionValue("solver", "simplex")
        solver.setOptionValue("time_limit", float(limit))
        solver.setOptionValue("simplex_strategy", 1)
        if solver.passModel(lp) != high.HighsStatus.kOk or solver.setBasis(basis) != high.HighsStatus.kOk:
            raise ValueError("HiGHS rejected the restart basis")
        solver.run()
        state = solver.getModelStatus()
        ok = state == high.HighsModelStatus.kOptimal
        if ok:
            basis = solver.getBasis()
        return SimpleNamespace(success=ok, status=0 if ok else int(state),
                               message=solver.modelStatusToString(state),
                               x=np.asarray(solver.getSolution().col_value) if ok else None)

    return run


def solve(counts, rhs, columns, inequalities, seconds, cut=None, rounds=1, warm_weights=None):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix, eye, hstack, vstack

    bundles, groups, caps, group_count = packed_profiles(counts)
    original, pair_rows = equality_matrix(counts, rhs, columns)
    lift = lift_matrix(bundles, len(counts))
    b = np.array([float(t) for t in rhs])
    n = len(bundles)
    x_scale = np.array([sum(b[r] for r in {pair_rows[i] for i, _ in bundle}) for bundle in bundles])
    y_scale = np.zeros(group_count)
    np.maximum.at(y_scale, groups, x_scale)
    weight_eq = (original @ lift).multiply(x_scale).multiply((1 / b)[:, None])
    group_eq = csc_matrix((x_scale / y_scale[groups], (groups, range(n))), shape=(group_count, n))
    equality = vstack([
        hstack([weight_eq, csc_matrix((len(rhs), group_count))]),
        hstack([group_eq, -eye(group_count, format="csc")]),
    ]).tocsc()
    active_columns = [i for i, cap in enumerate(caps) if cap < 1]
    capped_rows = list(range(len(active_columns)))
    projection = csc_matrix((
        [1.0] * len(capped_rows) +
        [-float(caps[i]) * y_scale[groups[i]] / x_scale[i] for i in active_columns],
        (capped_rows + capped_rows, active_columns + [n + groups[i] for i in active_columns]),
    ), shape=(len(capped_rows), n + group_count))

    restart = None
    if warm_weights is not None:
        x = np.array([sum(float(warm_weights.get(i, 0)) for i, _ in bundle) for bundle in bundles])
        y = np.zeros(group_count)
        np.add.at(y, groups, x)
        restart = restart_solver(np.r_[x / x_scale, y / y_scale])
    deadline = monotonic() + seconds
    statuses = []
    last = None
    for attempt in range(rounds):
        remaining = deadline - monotonic()
        if remaining <= 1:
            break
        ii, jj, vv = [], [], []
        for j, (row, _) in enumerate(inequalities):
            for i, c in row.items():
                ii.append(j)
                jj.append(i)
                vv.append(float(c))
        extras = csc_matrix((vv, (ii, jj)), shape=(len(inequalities), len(counts)))
        bounds = np.array([float(t) for _, t in inequalities])
        packed = (extras @ lift).multiply(x_scale).tocsr()
        row_scale = np.maximum(abs(packed).max(axis=1).toarray().ravel(), np.abs(bounds))
        row_scale[row_scale == 0] = 1
        packed = packed.multiply((1 / row_scale)[:, None]).tocsc()
        bound_scaled = bounds / row_scale
        inequality = vstack([projection,
            hstack([-packed, csc_matrix((len(inequalities), group_count))])]).tocsc()
        report = {"round": attempt + 1, "counts": len(counts), "bundles": n,
                  "overlap_inequalities": len(inequalities)}
        print(json.dumps(report), flush=True)
        limit = min(60, remaining) if cut is not None else remaining
        target = np.r_[np.ones(len(rhs)), np.zeros(group_count)]
        upper = np.r_[np.zeros(len(capped_rows)), -bound_scaled]
        if restart is None:
            result = linprog(np.zeros(n + group_count), A_eq=equality,
                             b_eq=target, A_ub=inequality, b_ub=upper,
                             options={"time_limit": limit}, method="highs-ipm")
        else:
            result = restart(equality, target, inequality, upper, limit)
        report.update(scipy_status=int(result.status), message=result.message)
        statuses.append(report)
        print(json.dumps(report), flush=True)
        if not result.success:
            break
        last = result, extras, packed, bound_scaled, inequalities
        if cut is None or attempt + 1 == rounds:
            break
        rows = cut(lift @ (result.x[:n] * x_scale))
        if not rows:
            break
        inequalities = inequalities + rows
    status = {"rounds": statuses}
    if last is None:
        return status, None
    result, extras, packed, bound_scaled, inequalities = last
    status["recovered_row_count"] = len(inequalities)
    approx = result.x[:n] * x_scale
    mass = result.x[n:] * y_scale
    slack = packed @ result.x[:n] - bound_scaled
    for tol in (1e-7, 1e-8, 1e-6):
        recovery = recover_face(bundles, groups, caps, approx, mass, tol)
        if recovery is None:
            continue
        tight = np.flatnonzero(abs(slack) <= tol)
        linear_rows = defaultdict(list)
        for j, r in enumerate(tight, start=len(rhs)):
            for i, coeff in inequalities[r][0].items():
                linear_rows[i].append((j, coeff))

        def exact_columns(selected):
            for i, col in zip(selected, columns(selected)):
                yield col + linear_rows[i]

        exact_matrix = vstack([original, extras[tight]]).tocsc()
        exact_rhs = rhs + [inequalities[r][1] for r in tight]
        status.update(recovery_columns=len(recovery), active_overlap_rows=len(tight))
        print(json.dumps(status), flush=True)
        candidate = rational_solution(recovery, exact_matrix, exact_rhs, exact_columns)
        if candidate is None:
            continue
        try:
            verify_overlap(candidate, counts, rhs, columns, inequalities)
        except ValueError as exc:
            status["recovery_error"] = str(exc)
            continue
        return status, candidate
    return status, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--seconds", type=int, default=150)
    args = parser.parse_args()
    counts, rhs, columns, _, _ = conditioned_model()
    overlaps = overlap_rows(counts)
    inequalities = overlap_inequalities(overlaps)
    if args.verify:
        raw = args.artifact.read_bytes()
        artifact = json.loads(gzip.decompress(raw) if args.artifact.suffix == ".gz" else raw)
        certificate = artifact.get("certificate")
        if certificate is None:
            raise SystemExit("This artifact has no exact feasibility certificate")
    else:
        status, certificate = solve(counts, rhs, columns, inequalities, args.seconds)
        save_artifact(args.artifact, {"solver": status, "certificate": certificate})
        if certificate is None:
            return
    report = verify_overlap(certificate, counts, rhs, columns, inequalities)
    values = {int(i): Fraction(w) for i, w in certificate["weights"]}
    report.update(gram_report(values, overlaps))
    print(json.dumps(report), flush=True)


if __name__ == "__main__":
    main()
