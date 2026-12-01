"""Exact certificates for the four-copy model with conditional projection caps."""

import argparse
from array import array
from collections import defaultdict
from fractions import Fraction
import gzip
import json
from math import comb, lcm, prod
from pathlib import Path

from four_copy_pair_moments import (
    K, N, compositions, model, multinomial, projection_cap_diagnostic,
    save_artifact, sectors, swap_probability, verify,
)


def packed_profiles(counts):
    """Average copy-pair swaps and eliminate rank-one profiles exactly."""
    data = sectors()
    traces = list(zip(*(trace for _, _, _, trace in data)))
    profiles = defaultdict(list)
    for i, (n, _) in enumerate(counts):
        a = tuple(sum(n[j] for j, (irrep, _, _, _) in enumerate(data) if irrep == k)
                  for k in range(4))
        overlap = Fraction(sum(prod(t**m for t, m in zip(trace, n)) for trace in traces), 24 * 4**N)
        factor = overlap * Fraction(multinomial(n), multinomial(a))
        profiles[a].append((i, factor))

    characters = (
        (1, (1, 3, 2, 3)), (6, (1, 1, 0, -1)), (3, (1, -1, 2, -1)),
        (8, (1, 0, -1, 0)), (6, (1, -1, 0, 1)),
    )
    for a in compositions(N, 4):
        dimension = Fraction(sum(size * prod(c**n for c, n in zip(char, a))
                                 for size, char in characters), 24)
        if sum(cap for _, cap in profiles.get(a, ())) != dimension:
            raise ValueError(f"Local projector traces disagree with invariant rank at {a}")

    bundles, groups, caps = [], [], []
    for group, members in enumerate(profiles.values()):
        rank = sum(cap for _, cap in members)
        if rank < 1 or rank.denominator != 1:
            raise ValueError("Projection factors should sum to an invariant-space dimension")
        if rank == 1:
            bundles.append(members)
            groups.append(group)
            caps.append(Fraction(1))
            continue
        by_count = {counts[i][0]: (i, cap) for i, cap in members}
        for i, cap in members:
            n = counts[i][0]
            swapped = tuple(n[j] for j in (0, 1, 3, 2, 4, 5, 7, 6, 8))
            other, other_cap = by_count[swapped]
            if cap != other_cap:
                raise ValueError("Copy-pair swap changed the cap")
            if i > other:
                continue
            orbit = [i] if i == other else [i, other]
            bundles.append([(j, Fraction(1, len(orbit))) for j in orbit])
            groups.append(group)
            caps.append(min(Fraction(1), len(orbit) * cap))
    return bundles, groups, caps, len(profiles)


def verify_capped(certificate, counts, rhs, columns):
    report = verify(certificate, counts, rhs, columns)
    diagnostic = projection_cap_diagnostic(certificate, counts)
    if diagnostic["projection_cap_violations"]:
        raise ValueError(f"Exact witness violates projection caps: {diagnostic}")
    return {**report, **diagnostic}


def conditioned_targets():
    """Exact rows for the five-site sector law conditioned on full swap weight."""
    data = sectors()
    probabilities = [swap_probability(i) for i in range(N + 1)]
    for row, k in enumerate(compositions(K, len(data))):
        negatives = sum(n for (_, sign, _, _), n in zip(data, k) if sign >= 2)
        factor = comb(N, K) * multinomial(k) * prod(
            Fraction(d, 27 if sign >= 2 else 54)**n
            for (_, sign, d, _), n in zip(data, k)
        )
        for outside in range(N - K + 1):
            b = negatives + outside
            if probabilities[b]:
                yield (b, row), factor * comb(N - K, outside) * probabilities[b]


def conditioned_diagnostic(certificate, counts, rhs, columns):
    weights = {int(i): Fraction(w) for i, w in certificate["weights"]}
    new_rhs = dict(conditioned_targets())
    by_row = defaultdict(Fraction)
    for (_, row), value in new_rhs.items():
        by_row[row] += value
    if any(value != rhs[row] for row, value in by_row.items()) or len(by_row) != comb(K + 8, 8):
        raise ValueError("Conditioned targets do not sum to the original five-site targets")

    observed = defaultdict(Fraction)
    for i, column in zip(weights, columns(weights)):
        _, (_, _, mp, mm) = counts[i]
        for row, value in column[1:]:
            observed[mp + mm, row] += weights[i] * value
    if any(index not in new_rhs for index in observed):
        raise ValueError("Unexpected conditioned row")
    missing = next((index for index in new_rhs if not observed[index]), None)
    if missing is not None:
        b, row = missing
        k = list(compositions(K, 9))[row]
        missing = {"negative_swap_count": b, "sector_counts": k, "target": str(new_rhs[missing])}
    return {
        "conditioned_equations_tested": len(new_rhs),
        "conditioned_violations": sum(observed[i] != value for i, value in new_rhs.items()),
        "zero_instead_of_positive_example": missing,
    }


def equality_matrix(counts, rhs, columns):
    from scipy.sparse import csc_matrix

    values, rows, offsets = array("i"), array("i"), array("i", [0])
    pair_rows = []
    for column in columns(range(len(counts))):
        pair_rows.append(column[0][0])
        for index, value in column:
            rows.append(index)
            values.append(value)
        offsets.append(len(rows))
    return csc_matrix((values, rows, offsets), shape=(len(rhs), len(counts)), dtype=float), pair_rows


def lift_matrix(bundles, n):
    from scipy.sparse import csc_matrix

    wi, bi, factors = [], [], []
    for i, bundle in enumerate(bundles):
        for j, factor in bundle:
            wi.append(j)
            bi.append(i)
            factors.append(float(factor))
    return csc_matrix((factors, (wi, bi)), shape=(n, len(bundles)))


def recover_face(bundles, groups, caps, approx, mass, active_tol):
    """Eliminate zero and tight coordinates from the numerical solution face."""
    by_group = defaultdict(list)
    for i, g in enumerate(groups):
        by_group[g].append(i)
    reduced = []
    for g, indexes in by_group.items():
        if mass[g] <= 0:
            continue
        positive = [i for i in indexes if approx[i] > 0]
        tight = [i for i in positive if caps[i] < 1 and
                 abs(approx[i] / mass[g] - float(caps[i])) <= active_tol]
        total = sum((caps[i] for i in tight), Fraction(0))
        free = [i for i in positive if i not in tight]
        if total > 1:
            return None
        fixed = [(j, c * caps[i]) for i in tight for j, c in bundles[i]]
        if total == 1:
            reduced.append(fixed)
        elif free:
            for i in free:
                reduced.append(fixed + [(j, c * (1 - total)) for j, c in bundles[i]])
        else:
            return None
    return reduced


def rational_solution(recovery, original, rhs, columns):
    import numpy as np
    from flint import fmpz_mat
    from scipy.linalg import qr

    n = len(recovery)
    if not n or n > len(rhs):
        return None
    dense = (original @ lift_matrix(recovery, original.shape[1])).toarray()
    b = np.array([float(x) for x in rhs])
    # Homogeneous active inequalities can have zero targets during recovery.
    scale = np.where(b == 0, np.maximum(abs(dense).max(axis=1), 1), abs(b))
    _, triangular, pivots = qr((dense / scale[:, None]).T, pivoting=True, mode="economic")
    if min(abs(triangular.diagonal()), default=0) < 1e-10:
        return None
    chosen = list(map(int, pivots[:n]))
    common = lcm(*(rhs[i].denominator for i in chosen))
    row_index = {i: j for j, i in enumerate(chosen)}
    matrix = [[0] * n for _ in chosen]
    needed = sorted({i for bundle in recovery for i, _ in bundle})
    sparse = {
        i: [(row_index[r], a) for r, a in col if r in row_index]
        for i, col in zip(needed, columns(needed))
    }
    denominators = []
    for j, bundle in enumerate(recovery):
        denominator = lcm(*(c.denominator for _, c in bundle))
        denominators.append(denominator)
        for i, c in bundle:
            for row, value in sparse[i]:
                matrix[row][j] += int(c * denominator) * value
    try:
        solution = fmpz_mat(matrix).solve(fmpz_mat([[int(rhs[i] * common)] for i in chosen]))
    except ZeroDivisionError:
        return None
    weights = defaultdict(Fraction)
    for j, bundle in enumerate(recovery):
        amount = Fraction(str(solution[j, 0])) * denominators[j] / common
        if amount < 0:
            return None
        for i, c in bundle:
            weights[i] += c * amount
    return {"weights": [[i, str(w)] for i, w in sorted(weights.items()) if w]}


def solve(counts, rhs, columns, time_limit):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix, eye, hstack, vstack

    bundles, groups, caps, group_count = packed_profiles(counts)
    original, pair_rows = equality_matrix(counts, rhs, columns)
    b = np.array([float(x) for x in rhs])
    n = len(bundles)
    x_scale = np.array([sum(b[r] for r in {pair_rows[i] for i, _ in bundle}) for bundle in bundles])
    y_scale = np.zeros(group_count)
    np.maximum.at(y_scale, groups, x_scale)
    weight_eq = (original @ lift_matrix(bundles, len(counts))).multiply(x_scale).multiply((1 / b)[:, None])
    group_eq = csc_matrix((x_scale / y_scale[groups], (groups, range(n))), shape=(group_count, n))
    equality = vstack([
        hstack([weight_eq, csc_matrix((len(rhs), group_count))]),
        hstack([group_eq, -eye(group_count, format="csc")]),
    ]).tocsc()
    active_columns = [i for i, cap in enumerate(caps) if cap < 1]
    capped_rows = list(range(len(active_columns)))
    inequality = csc_matrix((
        [1.0] * len(capped_rows) +
        [-float(caps[i]) * y_scale[groups[i]] / x_scale[i] for i in active_columns],
        (capped_rows + capped_rows, active_columns + [n + groups[i] for i in active_columns]),
    ), shape=(len(capped_rows), n + group_count))
    status = {"counts": len(counts), "bundles": n, "profiles": group_count,
              "nontrivial_caps": len(active_columns)}
    print(json.dumps(status), flush=True)
    result = linprog(np.zeros(n + group_count), A_eq=equality, b_eq=np.r_[np.ones(len(rhs)), np.zeros(group_count)],
                     A_ub=inequality, b_ub=np.zeros(len(capped_rows)),
                     options={"time_limit": time_limit}, method="highs-ipm")
    status.update(scipy_status=int(result.status), message=result.message)
    print(json.dumps(status), flush=True)
    if not result.success:
        return status, None
    approx = result.x[:n] * x_scale
    mass = result.x[n:] * y_scale
    status["positive_bundles"] = int((approx > 0).sum())
    for tol in (1e-7, 1e-8, 1e-6):
        recovery = recover_face(bundles, groups, caps, approx, mass, tol)
        if recovery is None:
            continue
        status["recovery_columns"] = len(recovery)
        print(json.dumps(status), flush=True)
        candidate = rational_solution(recovery, original, rhs, columns)
        if candidate is None:
            continue
        try:
            verify_capped(candidate, counts, rhs, columns)
        except ValueError as exc:
            status["recovery_error"] = str(exc)
            continue
        return status, candidate
    return status, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--seconds", type=int, default=170)
    args = parser.parse_args()
    counts, rhs, columns = model()
    if args.verify:
        raw = args.artifact.read_bytes()
        result = json.loads(gzip.decompress(raw) if args.artifact.suffix == ".gz" else raw)
        certificate = result.get("certificate")
        if certificate is None:
            raise SystemExit("This artifact has no exact feasibility certificate")
        report = verify_capped(certificate, counts, rhs, columns)
        packed_profiles(counts)
        report.update(conditioned_diagnostic(certificate, counts, rhs, columns))
        print(json.dumps(report))
        return
    status, certificate = solve(counts, rhs, columns, args.seconds)
    save_artifact(args.artifact, {"solver": status, "certificate": certificate})
    print(json.dumps(status))
    if certificate is not None:
        print(json.dumps(verify_capped(certificate, counts, rhs, columns)))


if __name__ == "__main__":
    main()
