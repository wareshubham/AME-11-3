"""Direct conic test of all four-copy Gram blocks and trace-one bounds."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import gzip
import json
from math import comb, lcm, sqrt
from pathlib import Path

from four_copy_conditioned_moments import conditioned_model
from four_copy_gram_cuts import centered_blocks_report, marginal_inequalities
from four_copy_overlap_grams import (
    all_blocks, evaluate, gram_report, overlap_inequalities, overlap_rows, verify_overlap,
)
from four_copy_pair_moments import N, save_artifact, swap_probability
from four_copy_projection_caps import equality_matrix, lift_matrix, packed_profiles


def read_weights(path):
    data = json.loads(gzip.decompress(path.read_bytes()))
    certificate = data.get("certificate")
    if certificate is None:
        certificate = data["capped"]["certificate"]
    return {int(i): Fraction(w) for i, w in certificate["weights"]}


def sparse_rows(rows, size):
    from scipy.sparse import csc_matrix

    ii, jj, vv = [], [], []
    for i, row in enumerate(rows):
        for j, value in row.items():
            if value:
                ii.append(i)
                jj.append(j)
                vv.append(float(value))
    return csc_matrix((vv, (ii, jj)), shape=(len(rows), size))


def conic_blocks(overlaps, seed, columns, polynomial_kernel=False):
    """Convert centered Gram blocks to scaled upper triangular conic rows."""
    keys = list(overlaps)
    index = {key: i for i, key in enumerate(keys)}
    raw = sparse_rows([row for row, _ in overlaps.values()], columns)
    normalized = raw.multiply([[1 / float(denom)] for _, denom in overlaps.values()])
    base = normalized @ seed
    rows, constants, margins, orders = [], [], [], []
    for (plus, minus, degree), sizes, block in all_blocks():
        if plus + minus == 0:
            continue  # Empty retained system has a fixed all-one Gram matrix.
        # Small centered blocks have the known probability-vector kernel.
        if polynomial_kernel:
            removal = max(0, 6 - plus - minus - degree)
            if removal:
                sizes = sizes[:-removal]
        elif degree == 0 and plus + minus <= 5:
            sizes = sizes[:-1]
        if not sizes:
            continue
        outside = N - plus - minus
        norm = [sqrt(2**degree * comb(outside - 2*degree, size-degree)) for size in sizes]
        dimension = 6**plus * 3**minus
        center = ([comb(outside, size) for size in sizes] if degree == 0 else [0] * len(sizes))
        diagonal = [
            (sum(c * base[index[key]] for key, c in block[i][i].items())
             - center[i]**2 / dimension) / norm[i]**2
            for i in range(len(sizes))
        ]
        scale = max(1e-10, 1 / dimension, *map(abs, diagonal))
        for j in range(len(sizes)):
            for i in range(j + 1):
                factor = (1 if i == j else sqrt(2)) / (scale * norm[i] * norm[j])
                rows.append({index[key]: -factor * c for key, c in block[i][j].items()})
                constants.append(-factor * center[i] * center[j] / dimension)
                margins.append(int(i == j))
        orders.append(len(sizes))
    return (sparse_rows(rows, len(keys)) @ normalized).tocsc(), constants, margins, orders


def kernel_report(values, overlaps):
    """Check the polynomial kernels on the full, centered rational blocks."""
    moments = {key: evaluate(row, values) / denom for key, (row, denom) in overlaps.items()}
    probabilities = [swap_probability(b) for b in range(N + 1)]
    checked = removed = reduced_blocks = 0
    for (plus, minus, degree), sizes, block in all_blocks():
        retained = plus + minus
        power = 5 - retained - degree
        if power < 0:
            reduced_blocks += 1
            continue
        outside = N - retained
        dimension = 6**plus * 3**minus
        center = [comb(outside, i) if degree == 0 else 0 for i in sizes]
        actual = [
            [sum(c * moments[k] for k, c in entry.items()) - Fraction(center[i] * center[j], dimension)
             for j, entry in enumerate(row)]
            for i, row in enumerate(block)
        ]
        for t in range(power + 1):
            vector = [probabilities[j + minus] * comb(j-degree, t) for j in sizes]
            if any(sum(a*b for a, b in zip(row, vector)) for row in actual):
                raise ValueError(f"Exact polynomial kernel failed at {(plus, minus, degree, t)}")
            checked += 1
        if retained:
            removed += min(power + 1, len(sizes))
            reduced_blocks += len(sizes) > power + 1
        else:
            removed += len(sizes)
    return {"polynomial_kernel_vectors_verified": checked, "block_directions_removed": removed,
            "remaining_psd_blocks": reduced_blocks}


def four_standard_sector_check(values, counts):
    index = {n: i for i, (n, _) in enumerate(counts)}
    plus = values.get(index[(7, 0, 0, 0, 4, 0, 0, 0, 0)], 0)
    minus = values.get(index[(7, 0, 0, 0, 0, 4, 0, 0, 0)], 0)
    return {"four_standard_sector_probabilities_equal": plus == minus,
            "all_positive_sector_has_zero_mass": plus == 0,
            "all_negative_sector_has_positive_mass": minus > 0,
            "all_negative_sector_mass_approx": float(minus)}


def profile_equations(rhs, columns, conditions):
    if not conditions:
        return rhs, columns
    equations = conditions["equations"]
    extra = defaultdict(list)
    for r, row in enumerate(equations, start=len(rhs)):
        for i, value in row:
            extra[i].append((r, value))

    def extended(selected):
        for i, col in zip(selected, columns(selected)):
            yield col + extra[i]

    return rhs + [Fraction(0)] * len(equations), extended


def tightened_caps(bundles, caps, conditions):
    if not conditions:
        return caps
    bounds = {int(i): Fraction(w) for i, w in conditions["bounds"]}
    return [min(cap, *(bounds[j] / c for j, c in bundle if j in bounds))
            if any(j in bounds for j, _ in bundle) else cap
            for cap, bundle in zip(caps, bundles)]


def verify_profile_bounds(values, counts, conditions):
    from four_copy_pair_moments import sectors

    data = sectors()
    profiles = [
        tuple(sum(n[i] for i, (rep, _, _, _) in enumerate(data) if rep == k) for k in range(4))
        for n, _ in counts
    ]
    masses = defaultdict(Fraction)
    for i, w in values.items():
        masses[profiles[i]] += w
    for i, bound in conditions["bounds"]:
        if values.get(i, 0) > Fraction(bound) * masses[profiles[i]]:
            raise ValueError(f"Exact operator-norm bound failed at count {i}")
    return len(conditions["bounds"])


def exact_report(certificate, counts, rhs, columns, overlaps, linear, conditions=None):
    report = verify_overlap(certificate, counts, rhs, columns, linear)
    values = {int(i): Fraction(w) for i, w in certificate["weights"]}
    index = {n: i for i, (n, _) in enumerate(counts)}
    for i, value in values.items():
        n = counts[i][0]
        swapped = tuple(n[j] for j in (0, 1, 3, 2, 4, 5, 7, 6, 8))
        if values.get(index[swapped], 0) != value:
            raise ValueError("Rational weights violate copy-pair exchange symmetry")
    report = {**report, **gram_report(values, overlaps), **centered_blocks_report(values, overlaps),
              **kernel_report(values, overlaps), **four_standard_sector_check(values, counts),
              "pair_exchange_symmetry": True}
    if conditions:
        report["profile_relations_checked"] = len(conditions["equations"])
        report["operator_bounds_checked"] = verify_profile_bounds(values, counts, conditions)
    failures = ("non_psd_blocks", "non_psd_centered_degree_zero_blocks", "marginal_upper_violations")
    if any(report[key] for key in failures):
        raise ValueError(f"Full Gram verification failed: {report}")
    return report


def solve(counts, rhs, columns, overlaps, linear, seeds, seconds, full=False, reduce=False, fixed_margin=None, conditions=None):
    import clarabel
    import numpy as np
    from scipy.linalg import qr
    from scipy.sparse import csc_matrix, eye, hstack, vstack

    bundles, groups, caps, group_count = packed_profiles(counts)
    support = set().union(*(w.keys() for w in seeds))
    kept = [i for i, bundle in enumerate(bundles) if full or any(j in support for j, _ in bundle)]
    if conditions and not full:
        group_sizes = Counter(groups)
        represented = {groups[i] for i in kept}
        kept = sorted(set(kept) | {i for i, g in enumerate(groups)
                                   if g in represented and group_sizes[g] <= 14})
    bundles, groups, caps = [bundles[i] for i in kept], [groups[i] for i in kept], [caps[i] for i in kept]
    groups_used = {g: i for i, g in enumerate(sorted(set(groups)))}
    groups = [groups_used[g] for g in groups]
    group_count = len(groups_used)
    caps = tightened_caps(bundles, caps, conditions)

    original, pair_rows = equality_matrix(counts, rhs, columns)
    lift = lift_matrix(bundles, len(counts))
    b = np.array([float(x) for x in rhs])
    n = len(bundles)
    nvar = n + group_count + 1
    x_scale = np.array([sum(b[r] for r in {pair_rows[i] for i, _ in bundle}) for bundle in bundles])
    y_scale = np.zeros(group_count)
    np.maximum.at(y_scale, groups, x_scale)
    packed_eq = (original @ lift).multiply(x_scale).tocsc()
    eq_scale = np.where(b == 0, abs(packed_eq).max(axis=1).toarray().ravel(), abs(b))
    eq_scale[eq_scale == 0] = 1
    eq = packed_eq.multiply((1 / eq_scale)[:, None])
    group_eq = csc_matrix((x_scale / y_scale[groups], (groups, range(n))), shape=(group_count, n))
    equalities = vstack([
        hstack([eq, csc_matrix((len(rhs), group_count + 1))]),
        hstack([group_eq, -eye(group_count, format="csc"), csc_matrix((group_count, 1))]),
    ]).tocsc()
    target_eq = np.r_[b / eq_scale, np.zeros(group_count)]
    equality_rank = equalities.shape[0]
    if reduce:
        _, r, pivots = qr(equalities.toarray().T, pivoting=True, mode="economic")
        diagonal = abs(r.diagonal())
        equality_rank = int(np.count_nonzero(diagonal > diagonal.max() * 1e-10))
        selected = sorted(pivots[:equality_rank])
        equalities = equalities[selected]
        target_eq = target_eq[selected]

    if fixed_margin is not None:
        equalities = vstack([equalities, csc_matrix(([1.0], ([0], [nvar-1])), shape=(1, nvar))]).tocsc()
        target_eq = np.r_[target_eq, fixed_margin]

    caps_columns = [i for i, cap in enumerate(caps) if cap < 1]
    cap_ids = list(range(len(caps_columns)))
    projection = csc_matrix((
        [1.0] * len(cap_ids) + [-float(caps[i]) * y_scale[groups[i]] / x_scale[i] for i in caps_columns],
        (cap_ids + cap_ids, caps_columns + [n + groups[i] for i in caps_columns]),
    ), shape=(len(cap_ids), nvar))
    linear_rows = sparse_rows([row for row, _ in linear], len(counts))
    bounds = np.array([float(b) for _, b in linear])
    packed = (linear_rows @ lift).multiply(x_scale).tocsc()
    scale = np.maximum(abs(packed).max(axis=1).toarray().ravel(), abs(bounds))
    scale[scale == 0] = 1
    inequalities = vstack([
        hstack([-eye(n, format="csc"), csc_matrix((n, group_count+1))]),
        projection,
        hstack([-packed.multiply((1/scale)[:, None]), csc_matrix((len(linear), group_count + 1))]),
    ]).tocsc()
    target_ineq = np.r_[np.zeros(n + len(cap_ids)), -bounds / scale]

    seed = np.array([float(seeds[0].get(i, 0)) for i in range(len(counts))])
    blocks, target_psd, margin_entries, orders = conic_blocks(overlaps, seed, len(counts), polynomial_kernel=reduce)
    psd = hstack([(blocks @ lift).multiply(x_scale),
                  csc_matrix((len(target_psd), group_count)),
                  csc_matrix(np.asarray(margin_entries)[:, None])]).tocsc()
    A = vstack([equalities, inequalities, psd]).tocsc()
    target = np.r_[target_eq, target_ineq, target_psd]
    q = np.r_[np.zeros(nvar - 1), -1.0 if fixed_margin is None else 0.0]
    cones = [clarabel.ZeroConeT(len(target_eq)), clarabel.NonnegativeConeT(len(target_ineq))]
    cones.extend(clarabel.PSDTriangleConeT(order) for order in orders)
    settings = clarabel.DefaultSettings()
    settings.time_limit = seconds
    settings.max_iter = 80
    settings.max_threads = 2
    settings.direct_solve_method = "faer"
    settings.chordal_decomposition_enable = False
    settings.verbose = True
    if fixed_margin is not None:
        settings.static_regularization_constant = 1e-7
        settings.dynamic_regularization_delta = 1e-6
        settings.max_step_fraction = 0.97
        settings.min_terminate_step_length = 1e-10
    report = {"bundle_variables": n, "all_columns": full, "matrix_shape": A.shape,
              "matrix_nonzeros": A.nnz, "reduced_psd_blocks": len(orders),
              "numerical_equality_rank": equality_rank, "polynomial_kernel": reduce, "fixed_margin": fixed_margin}
    print(json.dumps(report), flush=True)
    result = clarabel.DefaultSolver(csc_matrix((nvar, nvar)), q, A, target, cones, settings).solve()
    report.update(solver_status=str(result.status), iterations=result.iterations,
                  solve_time=result.solve_time, primal_residual=result.r_prim,
                  dual_residual=result.r_dual, margin=float(result.x[-1]))
    approx = np.array(result.x[:n]) * x_scale
    if not np.all(np.isfinite(approx)):
        return report, []
    return report, [[int(i), float(w)] for i, w in enumerate(lift @ approx) if w > 0]


def recover_rational(numerical_weights, counts, rhs, columns, overlaps, tolerance,
                     conditions=None, minimum_weight=0.0):
    """Correct a rounded point along an exact rational row and column basis."""
    from itertools import chain
    import numpy as np
    from flint import fmpz_mat
    from scipy.linalg import qr
    from scipy.sparse import vstack

    approximate = dict(numerical_weights)
    bundles, groups, caps, _ = packed_profiles(counts)
    kept = [i for i, b in enumerate(bundles)
            if sum(approximate.get(j, 0) for j, _ in b) > minimum_weight]
    bundles, groups, caps = [bundles[i] for i in kept], [groups[i] for i in kept], [caps[i] for i in kept]
    caps = tightened_caps(bundles, caps, conditions)
    x = np.array([sum(approximate.get(i, 0) for i, _ in b) for b in bundles])
    profile_index = defaultdict(list)
    for i, g in enumerate(groups):
        profile_index[g].append(i)
    mass = {g: sum(x[i] for i in indexes) for g, indexes in profile_index.items()}

    original, _ = equality_matrix(counts, rhs, columns)
    linear = overlap_inequalities(overlaps, distances=False) + marginal_inequalities(overlaps)
    lift = lift_matrix(bundles, len(counts))
    linear_rows = sparse_rows([row for row, _ in linear], len(counts))
    trial = lift @ x
    targets = np.array([float(b) for _, b in linear])
    magnitude = np.maximum(abs(linear_rows) @ trial, abs(targets))
    active = np.flatnonzero(abs(linear_rows @ trial - targets) <= tolerance * np.maximum(magnitude, 1e-20))
    conditional = []
    for i, cap in enumerate(caps):
        if cap < 1 and abs(x[i] / mass[groups[i]] - float(cap)) <= tolerance:
            row = {j: -cap.numerator for j in profile_index[groups[i]]}
            row[i] += cap.denominator
            conditional.append(row)

    end_linear = len(rhs) + len(active)
    combined = vstack([(original @ lift), (linear_rows[active] @ lift),
                       sparse_rows(conditional, len(bundles))]).tocsc()
    target = rhs + [linear[i][1] for i in active] + [Fraction(0)] * len(conditional)
    row_scale = np.maximum(abs(combined) @ x, np.abs(np.array([float(b) for b in target])))
    row_scale[row_scale == 0] = 1
    dense = combined.toarray() / row_scale[:, None]
    _, factor, pivots = qr(dense * np.sqrt(x), pivoting=True, mode="economic")
    diagonal = abs(factor.diagonal())
    rank = int(np.count_nonzero(diagonal > diagonal.max() * 1e-10))
    chosen_columns = list(map(int, pivots[:rank]))
    del factor
    _, _, pivots = qr(dense[:, chosen_columns].T, pivoting=True, mode="economic")
    chosen_rows = list(map(int, pivots[:rank]))
    del dense
    print(json.dumps({"recovery_rank": rank, "active_linear": len(active),
                      "active_caps": len(conditional), "bundle_variables": len(bundles)}), flush=True)

    bit_scale = 2**80
    lift_denominators = [lcm(*(c.denominator for _, c in b)) for b in bundles]
    scale = lcm(bit_scale * lcm(*lift_denominators), *(target[i].denominator for i in chosen_rows))
    initial = [round(bit_scale * w) for w in x]
    desired = [int(target[i] * scale) for i in chosen_rows]
    square = [[0] * rank for _ in range(rank)]
    inverse_rows = {row: i for i, row in enumerate(chosen_rows)}
    inverse_columns = {col: i for i, col in enumerate(chosen_columns)}
    assignment = {atom: (j, c) for j, bundle in enumerate(bundles) for atom, c in bundle}
    active_entries = defaultdict(list)
    for i, index in enumerate(active, start=len(rhs)):
        if i in inverse_rows:
            for j, a in linear[index][0].items():
                active_entries[j].append((i, a))
    atoms = sorted(assignment)
    for atom, col in zip(atoms, columns(atoms)):
        j, c = assignment[atom]
        current = int(c * initial[j] * (scale // bit_scale))
        jpos = inverse_columns.get(j)
        multiplier = int(c * lift_denominators[j])
        for row, v in chain(col, active_entries[atom]):
            i = inverse_rows.get(row)
            if i is not None:
                desired[i] -= current * v
                if jpos is not None:
                    square[i][jpos] += multiplier * v
    for pos, row in enumerate(conditional, start=end_linear):
        i = inverse_rows.get(pos)
        if i is None:
            continue
        for j, c in row.items():
            desired[i] -= initial[j] * (scale // bit_scale) * c
            jpos = inverse_columns.get(j)
            if jpos is not None:
                square[i][jpos] += lift_denominators[j] * c

    try:
        delta = fmpz_mat(square).solve(fmpz_mat([[v] for v in desired]))
    except ZeroDivisionError:
        return None
    corrected = [Fraction(w, bit_scale) for w in initial]
    for i, j in enumerate(chosen_columns):
        corrected[j] += Fraction(str(delta[i, 0])) * lift_denominators[j] / scale
    if min(corrected) < 0:
        print(json.dumps({"recovery_error": "Negative rational bundle weight",
                          "minimum": float(min(corrected))}), flush=True)
        return None
    weights = [[i, str(c * corrected[j])] for i, (j, c) in sorted(assignment.items()) if corrected[j]]
    return {"weights": weights}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--seed", type=Path, action="append", default=[])
    parser.add_argument("--seconds", type=int, default=150)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--reduce", action="store_true")
    parser.add_argument("--fixed-margin", type=float)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--verify-kernels", action="store_true")
    parser.add_argument("--recover", type=Path)
    parser.add_argument("--active-tolerance", type=float, default=1e-8)
    parser.add_argument("--profiles", type=Path)
    parser.add_argument("--minimum-bundle-weight", type=float, default=0.0)
    args = parser.parse_args()
    counts, rhs, columns, _, _ = conditioned_model()
    conditions = json.loads(gzip.decompress(args.profiles.read_bytes())) if args.profiles else None
    rhs, columns = profile_equations(rhs, columns, conditions)
    overlaps = overlap_rows(counts)
    linear = overlap_inequalities(overlaps) + marginal_inequalities(overlaps)
    if args.verify_kernels:
        print(json.dumps(kernel_report(read_weights(args.artifact), overlaps)))
        return
    if args.verify:
        artifact = json.loads(gzip.decompress(args.artifact.read_bytes()))
        certificate = artifact.get("certificate")
        if certificate is None:
            raise SystemExit("The artifact stores numerical weights, with no rational certificate")
        print(json.dumps(exact_report(certificate, counts, rhs, columns, overlaps, linear, conditions)))
        return
    if args.recover:
        data = json.loads(gzip.decompress(args.recover.read_bytes()))
        certificate = recover_rational(data["numerical_weights"], counts, rhs, columns, overlaps,
                                       args.active_tolerance, conditions, args.minimum_bundle_weight)
        if certificate is None:
            return
        try:
            report = exact_report(certificate, counts, rhs, columns, overlaps, linear, conditions)
        except ValueError as exc:
            print(json.dumps({"recovery_error": str(exc)}), flush=True)
            return
        save_artifact(args.artifact, {"solver": data["solver"], "certificate": certificate, "report": report})
        print(json.dumps(report), flush=True)
        return
    if not args.seed:
        parser.error("--seed is needed to scale the Gram blocks")
    if args.fixed_margin is not None:
        # The discarded distance inequalities follow from the PSD Gram matrices.
        linear = overlap_inequalities(overlaps, distances=False) + marginal_inequalities(overlaps)
    report, approx = solve(counts, rhs, columns, overlaps, linear,
                           [read_weights(p) for p in args.seed], args.seconds, args.full, args.reduce,
                           args.fixed_margin, conditions)
    print(json.dumps(report), flush=True)
    save_artifact(args.artifact, {"solver": report, "numerical_weights": approx, "certificate": None})


if __name__ == "__main__":
    main()
