"""Exact certificates for swap-conditioned four-copy sector equations."""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import cache
import gzip
import json
from math import comb
from pathlib import Path

from four_copy_pair_moments import N, model, multinomial, save_artifact, swap_probability, verify
from four_copy_projection_caps import (
    conditioned_targets, equality_matrix, rational_solution, solve as solve_capped, verify_capped,
)


SWAP_WEIGHTS = (10, 0, 2, 8, 4, 6)


def conditioned_model():
    counts, rhs, columns = model()
    conditioned = dict(conditioned_targets())
    local = max(row for _, row in conditioned) + 1
    pair = len(rhs) - local
    index = {k: i for i, k in enumerate(conditioned, start=pair)}
    rhs_new = rhs[local:] + list(conditioned.values())

    def conditioned_columns(selected):
        for i, column in zip(selected, columns(selected)):
            (_, _, mp, mm) = counts[i][1]
            yield [(column[0][0] - local, 1)] + [
                (index[mp + mm, row], value) for row, value in column[1:]
            ]

    column_groups = {b: [] for b in SWAP_WEIGHTS}
    for i, (_, (_, _, mp, mm)) in enumerate(counts):
        column_groups[mp + mm].append(i)
    row_groups = {b: [i for (weight, _), i in index.items() if weight == b] for b in SWAP_WEIGHTS}
    for b in SWAP_WEIGHTS:
        per_pair = sorted({col[0][0] for col in conditioned_columns(column_groups[b])})
        row_groups[b] = per_pair + row_groups[b]
    if sorted(r for rows in row_groups.values() for r in rows) != list(range(len(rhs_new))):
        raise ValueError("Swap-weight blocks do not partition the equations")
    return counts, rhs_new, conditioned_columns, column_groups, row_groups


def restrict(counts, rhs, columns, selected_columns, selected_rows):
    old_rows = {row: i for i, row in enumerate(selected_rows)}

    def block_columns(selected):
        for column in columns([selected_columns[i] for i in selected]):
            yield [(old_rows[row], v) for row, v in column]

    return [counts[i] for i in selected_columns], [rhs[r] for r in selected_rows], block_columns


def verify_block(certificate, counts, rhs, columns):
    if "separator" in certificate:
        y = [Fraction(t) for t in certificate["separator"]]
        if len(y) != len(rhs) or sum(a*b for a, b in zip(y, rhs)) >= 0:
            raise ValueError("Invalid block separator target")
        if any(sum(y[r]*v for r, v in col) < 0 for col in columns(range(len(counts)))):
            raise ValueError("Invalid block separator column")
        return {"certificate": "infeasible", "separator_value": str(sum(a*b for a, b in zip(y, rhs)))}
    weights = {int(i): Fraction(w) for i, w in certificate["weights"]}
    if any(not (0 <= i < len(counts) and w > 0) for i, w in weights.items()):
        raise ValueError("Invalid block weights")
    observed = [Fraction(0) for _ in rhs]
    for w, col in zip(weights.values(), columns(weights)):
        for row, value in col:
            observed[row] += w * value
    if observed != rhs:
        raise ValueError("Conditioned block constraints fail exactly")
    return {"certificate": "feasible", "positive_weights": len(weights)}


def phase_separator(matrix, scaled, rhs, pair_rows, seconds):
    """Use a numerical phase-one dual solely to propose a rational separator."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import eye, hstack

    rhs_float = np.array([float(w) for w in rhs])
    identity = eye(len(rhs), format="csc")
    columns = matrix.shape[1]
    result = linprog(np.r_[np.zeros(columns), np.ones(2 * len(rhs))],
                     A_eq=hstack([scaled, identity, -identity]),
                     b_eq=np.ones(len(rhs)), method="highs-ipm",
                     options={"time_limit": seconds})
    if not result.success or result.fun <= 1e-8:
        return None
    y_float = -result.eqlin.marginals / rhs_float
    y_float /= max(abs(y_float))
    for scale in (10**5, 10**8, 10**11, 10**13):
        y = np.rint(scale * y_float).astype(np.int64)
        deficit = min(np.asarray(matrix.T @ y).ravel())
        y[pair_rows] += max(0, -int(deficit))
        yield {"separator": [int(v) for v in y]}


def solve_block(counts, rhs, columns, seconds):
    import numpy as np
    from scipy.optimize import linprog

    matrix, pair_rows = equality_matrix(counts, rhs, columns)
    probabilities = np.array([float(p) for p in rhs])
    scaled = matrix.multiply(probabilities[pair_rows]).multiply((1 / probabilities)[:, None]).tocsc()
    result = linprog(np.zeros(len(counts)), A_eq=scaled, b_eq=np.ones(len(rhs)),
                     method="highs-ipm", options={"time_limit": seconds})
    report = {"scipy_status": int(result.status), "message": result.message,
              "equations": len(rhs), "counts": len(counts)}
    if result.success:
        support = np.flatnonzero(result.x > 0)
        recovery = [[(int(i), Fraction(1))] for i in support]
        candidate = rational_solution(recovery, matrix, rhs, columns)
        if candidate is not None:
            try:
                report.update(verify_block(candidate, counts, rhs, columns))
                return report, candidate
            except ValueError as exc:
                report["recovery_error"] = str(exc)
    if result.status == 2:
        for candidate in phase_separator(matrix, scaled, rhs, sorted(set(pair_rows)), seconds):
            try:
                report.update(verify_block(candidate, counts, rhs, columns))
                return report, candidate
            except ValueError:
                continue
    return report, None


@cache
def signed_subset_count(size, negative, retained):
    return sum(
        (-1)**j * comb(negative, j) * comb(size - negative, retained - j)
        for j in range(max(0, retained - size + negative), min(retained, negative) + 1)
    )


def pair_overlap_diagnostic(certificate, counts):
    """Check all measured overlaps for fully postselected copy pairs."""
    sums = defaultdict(Fraction)
    pair_counts = sorted({m for _, m in counts})
    probabilities = [swap_probability(i) for i in range(N + 1)]
    for i, value in certificate["weights"]:
        n, m = counts[i]
        pp, _, _, mm = m
        weight = Fraction(value)
        plus = [signed_subset_count(pp, n[1], a) for a in range(pp + 1)]
        minus = [signed_subset_count(mm, n[8], a) for a in range(mm + 1)]
        for a, first in enumerate(plus):
            for b, second in enumerate(minus):
                sums[m, a, b] += weight * (first * second)
    overlaps = {}
    lower_violations = 0
    lower_example = None
    for m in pair_counts:
        pp, pm, mp, mm = m
        mass = probabilities[mp + mm] * probabilities[pm + mm] * multinomial(m)
        for a in range(pp + 1):
            for b in range(mm + 1):
                key = (m, a, b)
                value = sums[key] / (mass * comb(pp, a) * comb(mm, b))
                overlaps[key] = value
                bound = Fraction(0)
                if pm == 0 and mp == 0:
                    rank = min(6**a * 3**b, 6**(pp-a) * 3**(mm-b))
                    bound = Fraction(1, rank)
                if value < bound:
                    lower_violations += 1
                    if lower_example is None:
                        lower_example = {"flags": m, "subset": (a, b), "bound": str(bound),
                                         "overlap": float(value)}
    distance_violations = 0
    distance_example = None
    for (m, a, b), value in overlaps.items():
        _, pm, mp, mm = m
        if not (pm or mp):
            continue
        first, second = mp + mm, pm + mm
        first_diag = overlaps[(N - first, 0, 0, first), a, b]
        second_diag = overlaps[(N - second, 0, 0, second), a, b]
        if 2 * value > first_diag + second_diag:
            distance_violations += 1
            if distance_example is None:
                distance_example = {"flags": m, "subset": (a, b),
                                    "positive_excess": float(2 * value - first_diag - second_diag)}
    return {"overlap_values_checked": len(overlaps), "lower_violations": lower_violations,
            "distance_violations": distance_violations, "first_lower_violation": lower_example,
            "first_distance_violation": distance_example}


def verify_artifact(artifact, counts, rhs, columns, column_groups, row_groups):
    reports = {}
    weights = []
    for key, block in artifact["blocks"].items():
        certificate = block.get("certificate")
        if certificate is None:
            continue
        b = int(key)
        local = restrict(counts, rhs, columns, column_groups[b], row_groups[b])
        reports[key] = verify_block(certificate, *local)
        if "weights" in certificate:
            weights.extend((column_groups[b][i], p) for i, p in certificate["weights"])
    if len(reports) == len(SWAP_WEIGHTS) and all(x["certificate"] == "feasible" for x in reports.values()):
        reports["full_uncapped"] = verify({"weights": weights}, counts, rhs, columns)
    if artifact.get("capped", {}).get("certificate") is not None:
        certificate = artifact["capped"]["certificate"]
        reports["capped"] = verify_capped(certificate, counts, rhs, columns)
        sector_index = {n: i for i, (n, _) in enumerate(counts)}
        values = {int(i): Fraction(w) for i, w in certificate["weights"]}
        for i, w in values.items():
            n = counts[i][0]
            swapped = tuple(n[j] for j in (0, 1, 3, 2, 4, 5, 7, 6, 8))
            if values.get(sector_index[swapped], 0) != w:
                raise ValueError("Capped witness is not invariant under exchanging copy pairs")
        reports["capped"]["pair_exchange_symmetry"] = True
        reports["pair_overlap_diagnostic"] = pair_overlap_diagnostic(certificate, counts)
    if not reports:
        raise ValueError("Artifact has no exact certificate")
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--block-seconds", type=int, default=13)
    parser.add_argument("--cap-seconds", type=int, default=115)
    args = parser.parse_args()
    structure = conditioned_model()
    if args.verify:
        raw = args.artifact.read_bytes()
        artifact = json.loads(gzip.decompress(raw) if args.artifact.suffix == ".gz" else raw)
        print(json.dumps(verify_artifact(artifact, *structure)))
        return
    counts, rhs, columns, column_groups, row_groups = structure
    artifact = {"blocks": {}}
    for b in SWAP_WEIGHTS:
        local = restrict(counts, rhs, columns, column_groups[b], row_groups[b])
        report, candidate = solve_block(*local, args.block_seconds)
        artifact["blocks"][str(b)] = {"report": report, "certificate": candidate}
        save_artifact(args.artifact, artifact)
        print(json.dumps({"swap_weight": b, **report}), flush=True)
        if report.get("certificate") == "infeasible":
            return
    if args.cap_seconds:
        report, candidate = solve_capped(counts, rhs, columns, args.cap_seconds)
        artifact["capped"] = {"report": report, "certificate": candidate}
        save_artifact(args.artifact, artifact)
    print(json.dumps(verify_artifact(artifact, *structure)))


if __name__ == "__main__":
    main()
