"""Exact four-copy projector count constraints with independent copy pairs."""

import argparse
from array import array
from fractions import Fraction
import gzip
from itertools import permutations
import json
from math import comb, factorial, lcm, prod
from pathlib import Path


N = 11
K = 5


def compositions(total, size):
    if size == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, size - 1):
            yield (first, *rest)


def bounded_compositions(total, bounds):
    if len(bounds) == 1:
        if total <= bounds[0]:
            yield (total,)
        return
    for first in range(min(total, bounds[0]) + 1):
        for rest in bounded_compositions(total - first, bounds[1:]):
            yield (first, *rest)


def multinomial(parts):
    return factorial(sum(parts)) // prod(factorial(x) for x in parts)


def compose(a, b):
    return tuple(a[b[i]] for i in range(4))


def sectors():
    group = list(permutations(range(4)))
    identity = group[0]
    swap1, swap2 = (1, 0, 2, 3), (0, 1, 3, 2)
    subgroup = (identity, swap1, swap2, compose(swap1, swap2))
    matchings = [
        {frozenset((0, 1)), frozenset((2, 3))},
        {frozenset((0, 2)), frozenset((1, 3))},
        {frozenset((0, 3)), frozenset((1, 2))},
    ]

    def characters(p):
        seen = set()
        cycles = 0
        for i in range(4):
            if i in seen:
                continue
            cycles += 1
            while i not in seen:
                seen.add(i)
                i = p[i]
        standard = sum(i == p[i] for i in range(4)) - 1
        fixed_matchings = sum({frozenset(p[i] for i in pair) for pair in m} == m for m in matchings)
        return (1, standard, fixed_matchings - 1, (-1)**cycles * standard), cycles

    cache = {p: characters(p) for p in group}
    data = []
    for irrep in range(4):
        multiplicity = sum(3**cycles * char[irrep] for char, cycles in cache.values()) // 24
        for sign in range(4):
            a = 1 if sign < 2 else -1
            b = 1 if sign % 2 == 0 else -1
            traces = tuple(
                sum(scalar * cache[compose(h, p)][0][irrep]
                    for scalar, h in zip((1, a, b, a*b), subgroup))
                for p in group
            )
            if traces[0]:
                if traces[0] != 4:
                    raise ValueError("Unexpected sign eigenspace rank")
                data.append((irrep, sign, multiplicity, traces))
    if len(data) != 9 or sum(d for _, _, d, _ in data) != 81:
        raise ValueError("Incorrect local decomposition")
    return data


def swap_probability(negative):
    value = Fraction(0)
    for k in range(N + 1):
        character_sum = sum(
            (-1)**j * comb(negative, j) * comb(N - negative, k - j)
            for j in range(max(0, k - (N - negative)), min(k, negative) + 1)
        )
        value += Fraction(character_sum, 3**min(k, N-k))
    return value / 2**N


def model():
    data = sectors()
    ranks = [d for _, _, d, _ in data]
    sign = [s for _, s, _, _ in data]
    traces = list(zip(*(t for _, _, _, t in data)))
    local_counts = list(compositions(K, 9))
    pair_probs = [swap_probability(i) for i in range(N + 1)]
    if any(p < 0 for p in pair_probs) or sum(comb(N, k) * p for k, p in enumerate(pair_probs)) != 1:
        raise ValueError("Invalid pair probabilities")
    pairs = {}
    for pair_count in compositions(N, 4):
        _, pm, mp, mm = pair_count
        probability = pair_probs[mp + mm] * pair_probs[pm + mm]
        if probability:
            pairs[pair_count] = probability * multinomial(pair_count)

    def global_counts():
        for full in compositions(N, 9):
            pair_count = tuple(sum(full[i] for i in range(9) if sign[i] == s) for s in range(4))
            if pair_count not in pairs:
                continue
            support = sum(prod(t**n for t, n in zip(trace, full)) for trace in traces)
            if support < 0:
                raise ValueError("A projection overlap is negative")
            if support:
                yield full, pair_count

    counts = list(global_counts())
    row_index = {p: i for i, p in enumerate(local_counts)}
    pair_index = {p: len(local_counts) + i for i, p in enumerate(pairs)}
    rhs = [
        Fraction(comb(N, K) * multinomial(k) * prod(d**n for d, n in zip(ranks, k)), 81**K)
        for k in local_counts
    ] + list(pairs.values())

    def columns(selected):
        for i in selected:
            counts_at_all_sites, pair_count = counts[i]
            small = bounded_compositions(K, counts_at_all_sites)
            yield [(pair_index[pair_count], 1)] + [
                (row_index[k], prod(comb(n, h) for n, h in zip(counts_at_all_sites, k)))
                for k in small
            ]

    return counts, rhs, columns


def verify(certificate, counts, rhs, columns):
    if "separator" in certificate:
        y = [Fraction(x) for x in certificate["separator"]]
        if len(y) != len(rhs) or sum(a*b for a, b in zip(y, rhs)) >= 0:
            raise ValueError("Invalid separator value")
        if any(sum(y[i]*a for i, a in col) < 0 for col in columns(range(len(counts)))):
            raise ValueError("A column violates the separation inequality")
        return {"certificate": "infeasible", "equations": len(rhs), "counts": len(counts)}

    weights = {int(i): Fraction(x) for i, x in certificate["weights"]}
    if not all(0 <= i < len(counts) and w > 0 for i, w in weights.items()) or sum(weights.values()) != 1:
        raise ValueError("Invalid weights")
    totals = [Fraction(0) for _ in rhs]
    for w, col in zip(weights.values(), columns(weights)):
        for i, a in col:
            totals[i] += w*a
    if totals != rhs:
        raise ValueError("Marginal equations fail")
    return {"certificate": "feasible", "equations": len(rhs), "counts": len(counts),
            "positive_weights": len(weights)}


def projection_cap_diagnostic(certificate, counts):
    """Check the joint sector bound conditioned on the representation counts."""
    data = sectors()
    traces = list(zip(*(trace for _, _, _, trace in data)))
    profiles = {}
    weights = []
    for i, value in certificate["weights"]:
        full, _ = counts[i]
        profile = tuple(sum(full[j] for j, (irrep, _, _, _) in enumerate(data) if irrep == k)
                        for k in range(4))
        w = Fraction(value)
        profiles[profile] = profiles.get(profile, 0) + w
        weights.append((full, profile, w))
    violations = 0
    singleton_example = None
    for full, profile, w in weights:
        overlap = Fraction(sum(prod(t**n for t, n in zip(trace, full)) for trace in traces), 24 * 4**N)
        cap = overlap * Fraction(multinomial(full), multinomial(profile))
        if w > cap * profiles[profile]:
            violations += 1
            if singleton_example is None and w == profiles[profile]:
                singleton_example = {"count": full, "profile": profile, "cap_ratio": str(cap)}
    return {"projection_cap_violations": violations, "singleton_example": singleton_example}


def save_artifact(path, result):
    raw = (json.dumps(result) + "\n").encode()
    path.write_bytes(gzip.compress(raw, mtime=0) if path.suffix == ".gz" else raw)


def single_row_diagnostic(counts, rhs, columns):
    """Bound each five-site equation using the exact mass in each sign group."""
    row_count = comb(K + 8, 8)
    maxima = [[0] * row_count for _ in rhs[row_count:]]
    totals = [0] * (len(rhs) - row_count)
    minima = [dict() for _ in totals]
    for column in columns(range(len(counts))):
        group = column[0][0] - row_count
        totals[group] += 1
        for row, value in column[1:]:
            maxima[group][row] = max(maxima[group][row], value)
            count, old = minima[group].get(row, (0, value))
            minima[group][row] = (count + 1, min(value, old))
    for group, number in enumerate(totals):
        if not number:
            y = [0] * len(rhs)
            y[row_count + group] = -1
            return {"separator": y}, {"empty_pair_group": group}

    upper_margins = []
    lower_margins = []
    for row in range(row_count):
        upper = [values[row] for values in maxima]
        lower = [
            minimum if hits == total else 0
            for values, total in zip(minima, totals)
            for hits, minimum in [values.get(row, (0, 0))]
        ]
        upper_margin = sum(c*b for c, b in zip(upper, rhs[row_count:])) - rhs[row]
        lower_margin = rhs[row] - sum(c*b for c, b in zip(lower, rhs[row_count:]))
        upper_margins.append(upper_margin)
        lower_margins.append(lower_margin)
        if upper_margin < 0 or lower_margin < 0:
            y = [0] * row_count
            if upper_margin < 0:
                y[row] = -1
                y.extend(upper)
            else:
                y[row] = 1
                y.extend(-c for c in lower)
            return {"separator": y}, {"separated_row": row}
    return None, {"empty_pair_groups": 0, "rows_tested": row_count,
                  "minimum_upper_margin": str(min(upper_margins)),
                  "minimum_lower_margin": str(min(lower_margins))}


def solve(counts, rhs, columns):
    import numpy as np
    from scipy.linalg import qr
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix, hstack

    values, rows, offsets = array("i"), array("i"), array("i", [0])
    for column in columns(range(len(counts))):
        for index, value in column:
            rows.append(index)
            values.append(value)
        offsets.append(len(rows))
    mat = csc_matrix((values, rows, offsets), shape=(len(rhs), len(counts)), dtype=float)
    b = np.array([float(x) for x in rhs])
    # Normalize each sign group by its exact probability and each row by
    # its target. The solver then works with right sides equal to one.
    column_scales = b[[rows[offsets[j]] for j in range(mat.shape[1])]]
    scaled = mat.multiply(column_scales).multiply((1 / b)[:, None]).tocsc()
    result = linprog(np.zeros(mat.shape[1]), A_eq=scaled, b_eq=np.ones(len(b)),
                     options={"time_limit": 55}, method="highs-ipm")
    status = {"scipy_status": int(result.status), "message": result.message,
              "equations": len(rhs), "counts": len(counts)}
    if result.status == 2:
        # A phase-one slack exposes a dual functional for exact checking.
        relaxed = hstack([mat, b[:, None], -b[:, None]]).tocsc()
        objective = np.r_[np.zeros(mat.shape[1]), 1, 1]
        phase_one = linprog(objective, A_eq=relaxed, b_eq=b, method="highs-ds",
                            options={"time_limit": 20})
        if phase_one.success and phase_one.fun > 0:
            dual = -phase_one.eqlin.marginals
            for scale in (10**5, 10**8, 10**11):
                y = np.round(scale * dual).astype(np.int64)
                # The sum of the pair rows is the all-one row.
                pair_start = comb(K + 8, 8)
                correction = max(0, -min(np.asarray(mat.T @ y).ravel()))
                y[pair_start:] += int(correction)
                candidate = {"separator": [int(v) for v in y]}
                try:
                    verify(candidate, counts, rhs, columns)
                except ValueError:
                    continue
                return status, candidate
        return status, None

    if not result.success:
        return status, None
    status["max_residual"] = float(max(abs(mat @ (column_scales * result.x) - b)))
    support = np.flatnonzero(result.x > 0)
    status["support_size"] = len(support)
    from flint import fmpz_mat

    dense = mat[:, support].toarray()
    _, _, pivots = qr(dense.T, pivoting=True, mode="economic")
    selected = list(map(int, pivots[:len(support)]))
    denominator = lcm(*(rhs[i].denominator for i in selected))
    square = fmpz_mat(dense[selected].astype(int).tolist())
    exact_rhs = fmpz_mat([[int(rhs[i]*denominator)] for i in selected])
    try:
        exact = square.solve(exact_rhs)
    except ZeroDivisionError:
        return status, None
    weights = [[int(i), str(Fraction(str(exact[j, 0])) / denominator)]
               for j, i in enumerate(support) if exact[j, 0]]
    candidate = {"weights": weights}
    try:
        verify(candidate, counts, rhs, columns)
    except ValueError:
        return status, None
    return status, candidate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--single-row", action="store_true")
    args = parser.parse_args()
    counts, rhs, columns = model()
    if args.verify:
        raw = args.artifact.read_bytes()
        artifact = json.loads(gzip.decompress(raw) if args.artifact.suffix == ".gz" else raw)
        certificate = artifact.get("certificate")
        if certificate is None:
            raise SystemExit("This artifact has no feasibility or infeasibility certificate")
        report = verify(certificate, counts, rhs, columns)
        if "weights" in certificate:
            report.update(projection_cap_diagnostic(certificate, counts))
        print(json.dumps(report))
        return
    if args.single_row:
        certificate, status = single_row_diagnostic(counts, rhs, columns)
        print(json.dumps(status))
        if certificate is not None:
            print(json.dumps(verify(certificate, counts, rhs, columns)))
        save_artifact(args.artifact, {"diagnostic": status, "certificate": certificate})
        return
    status, certificate = solve(counts, rhs, columns)
    save_artifact(args.artifact, {"solver": status, "certificate": certificate})
    print(json.dumps(status))
    if certificate is not None:
        print(json.dumps(verify(certificate, counts, rhs, columns)))


if __name__ == "__main__":
    main()
