"""Test the archived realignment witness against all nine-label five-site moments."""

import argparse
from array import array
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from math import comb, lcm, prod
from pathlib import Path

from three_copy_realignment import multinomial, sector_masses, signed_orbits, word_norms
from three_copy_swap_realignment import per_swap_word, split_coordinates


LOCAL_RANKS = (1, 1, 8, 8, 8, 8, 27, 10, 10)
N = 11
ORDER = 5


def compositions(n, length):
    if length == 1:
        yield (n,)
        return
    for first in range(n + 1):
        for tail in compositions(n - first, length - 1):
            yield (first,) + tail


def shape(count):
    tss, taa, ass, aaa, asa, aas, oss, osa, oas = count
    return tss + ass + oss, taa + aaa, asa + osa, aas + oas


def subcounts(count, degree):
    """Yield each size-degree subcount and its multiset binomial weight."""
    if len(count) == 1:
        if degree <= count[0]:
            yield (degree,), comb(count[0], degree)
        return
    total_tail = sum(count[1:])
    for first in range(max(0, degree - total_tail), min(count[0], degree) + 1):
        for tail, coefficient in subcounts(count[1:], degree - first):
            yield (first,) + tail, comb(count[0], first) * coefficient


def demands(path):
    weights = list(map(Fraction, json.loads(path.read_text())["weights"]))
    reps, lookup = signed_orbits()
    if len(weights) != len(reps) or sum(reps[0]) != N:
        raise ValueError("Unexpected archived witness size")
    source = {c: sign * weights[i] for c, (i, sign) in lookup.items() if sign}
    coordinates, norms = split_coordinates()
    masses = sector_masses(N)
    lower = {}
    for counts, norm in word_norms(source, N, coordinates, norms).items():
        s = sum(counts[2:])
        if not masses[s]:
            raise ValueError("A zero input sector has a nonzero realignment demand")
        lower[counts + (0, 0, 0)] = multinomial(counts) * 8**(2*s) * norm / masses[s]
    return lower


def model(path):
    swap = per_swap_word(N)
    shape_masses = {
        c: multinomial(c) * swap[c[1] + c[2]] * swap[c[1] + c[3]]
        for c in compositions(N, 4) if swap[c[1] + c[2]] and swap[c[1] + c[3]]
    }
    if sum(shape_masses.values()) != 1 or any(value < 0 for value in shape_masses.values()):
        raise ValueError("The exact swap-shape law is invalid")
    lower = demands(path)
    fixed = {}
    for sh, weight in shape_masses.items():
        ss, aa, sa, aas = sh
        if not (sa or aas):
            count = (ss, aa, 0, 0, 0, 0, 0, 0, 0)
            fixed[count] = weight / (6**ss * 3**aa)
            if lower.get(count) != fixed[count]:
                raise ValueError("The fixed trivial-isotypic weight disagrees with the archived demand")
    cells = [count for count in compositions(N, len(LOCAL_RANKS)) if shape(count) in shape_masses and count not in fixed]
    if not set(lower).issubset(set(cells) | set(fixed)):
        raise ValueError("A lower bound occurs on a forbidden swap shape")
    moments = list(compositions(ORDER, len(LOCAL_RANKS)))
    moment_targets = [Fraction(multinomial(count + (N - ORDER,)) * prod(r**v for r, v in zip(LOCAL_RANKS, count)),
                               81**ORDER) for count in moments]
    targets = list(shape_masses.values()) + moment_targets
    shape_index = {key: i for i, key in enumerate(shape_masses)}
    moment_index = {key: len(shape_index) + i for i, key in enumerate(moments)}

    def column(count):
        yield shape_index[shape(count)], 1
        for sample, coefficient in subcounts(count, ORDER):
            yield moment_index[sample], coefficient

    residual = targets.copy()
    for count, weight in lower.items():
        for i, coefficient in column(count):
            residual[i] -= coefficient * weight
    return cells, lower, shape_masses, column, targets, residual


def exact_weights(certificate, cells, column, residual):
    from flint import fmpq, fmpq_mat

    support = certificate["support_indices"]
    selected_rows = certificate["selected_rows"]
    size = len(support)
    if not size or size != len(selected_rows) or len(set(support)) != size or len(set(selected_rows)) != size:
        raise ValueError("Expected a distinct square basis")
    if any(type(j) is not int or not 0 <= j < len(cells) for j in support):
        raise ValueError("Invalid support column")
    if any(type(i) is not int or not 0 <= i < len(residual) for i in selected_rows):
        raise ValueError("Invalid basis row")
    columns = [dict(column(cells[j])) for j in support]
    coefficients = fmpq_mat(size, size, [values.get(i, 0) for i in selected_rows for values in columns])
    targets = [fmpq(residual[i].numerator, residual[i].denominator) for i in selected_rows]
    solution = coefficients.solve(fmpq_mat(size, 1, targets), algorithm="dixon")
    return {cells[j]: Fraction(str(solution[i, 0])) for i, j in enumerate(support)}


def verify_primal(certificate, data):
    cells, lower, _, column, targets, residual = data
    extra = exact_weights(certificate, cells, column, residual)
    if any(weight < 0 for weight in extra.values()):
        raise ValueError("Exact recovery gives a negative mass")
    remaining = targets.copy()
    for count in lower.keys() | extra.keys():
        weight = lower.get(count, 0) + extra.get(count, 0)
        for i, value in column(count):
            remaining[i] -= weight * value
    if any(remaining):
        raise ValueError("The recovered rational law fails an original equation")
    return {"status": "exact_feasible", "certificate_basis_size": len(extra),
            "largest_denominator_bits": max(w.denominator.bit_length() for w in extra.values())}


def verify_dual(certificate, data):
    cells, _, _, column, _, residual = data
    multipliers = [Fraction(y) for y in certificate["multipliers"]]
    if len(multipliers) != len(residual):
        raise ValueError("Wrong exact separator length")
    value = sum(y * b for y, b in zip(multipliers, residual))
    if value >= 0:
        raise ValueError("The separator must have a strictly negative residual value")
    common = lcm(*(y.denominator for y in multipliers))
    integers = [int(y * common) for y in multipliers]
    if any(sum(integers[i] * a for i, a in column(count)) < 0 for count in cells):
        raise ValueError("The exact separator is negative on a feasible column")
    return {"status": "exact_infeasible_for_archived_witness", "separator_value": str(value)}


def search(data, seconds, method):
    import numpy as np
    from scipy.linalg import qr
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix, diags

    cells, _, shapes, column, targets, residual = data
    negative = next((i for i, value in enumerate(residual) if value < 0), None)
    if negative is not None:
        certificate = {"type": "separator", "multipliers": [str(int(i == negative)) for i in range(len(residual))]}
        return certificate, verify_dual(certificate, data)
    indices, values, indptr = array("i"), array("i"), array("i", [0])
    for count in cells:
        for i, a in column(count):
            indices.append(i)
            values.append(a)
        indptr.append(len(values))
    raw = csc_matrix((values, indices, indptr), shape=(len(targets), len(cells)))
    raw.sort_indices()
    inverse = np.asarray([float(1 / t) for t in targets])
    masses = np.asarray([float(shapes[shape(c)]) for c in cells])
    matrix = (diags(inverse) @ raw @ diags(masses)).tocsc()
    rhs = np.asarray(residual, dtype=float) * inverse
    result = linprog(np.zeros(len(cells)), A_eq=matrix, b_eq=rhs,
                     bounds=(0, None), method=method,
                     options={"time_limit": seconds, "primal_feasibility_tolerance": 1e-9,
                              "dual_feasibility_tolerance": 1e-9})
    status = {"solver_method": method, "solver_status": int(result.status), "solver_message": result.message,
              "solver_iterations": int(result.nit), "matrix_nonzeros": int(matrix.nnz)}
    print(json.dumps(status, sort_keys=True), flush=True)
    if result.success:
        support = np.flatnonzero(result.x > 0)
        if not len(support) or len(support) > len(targets):
            return None, status
        _, _, pivots = qr(matrix[:, support].toarray().T, pivoting=True, mode="economic", check_finite=False)
        certificate = {"type": "basis", "support_indices": support.tolist(),
                       "selected_rows": pivots[:len(support)].tolist()}
        try:
            return certificate, {**status, **verify_primal(certificate, data)}
        except (ValueError, ZeroDivisionError) as exc:
            return None, {**status, "exact_recovery_error": str(exc)}
    if result.status != 2:
        return None, status
    dual = linprog(rhs, A_ub=-matrix.T, b_ub=np.zeros(len(cells)), bounds=(-1, 1),
                   method="highs-ds", options={"time_limit": 25.0})
    if not dual.success or dual.fun >= 0:
        return None, {**status, "separator_search_status": int(dual.status)}
    denominator = 10**12
    y = [Fraction(round(value * denominator), denominator) / target for value, target in zip(dual.x, targets)]
    common = lcm(*(value.denominator for value in y))
    integers = [int(value * common) for value in y]
    minimum = min(sum(integers[i] * a for i, a in column(count)) for count in cells)
    for i in range(len(shapes)):
        y[i] += Fraction(max(0, -minimum), common)
    certificate = {"type": "separator", "multipliers": list(map(str, y))}
    try:
        return certificate, {**status, **verify_dual(certificate, data)}
    except ValueError as exc:
        return None, {**status, "exact_recovery_error": str(exc)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=float, default=145)
    parser.add_argument("--method", choices=("highs-ds", "highs-ipm"), default="highs-ds")
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    data = model(args.witness)
    cells, lower, shapes, _, targets, _ = data
    summary = {"free_cells": len(cells), "positive_swap_shapes": len(shapes),
               "five_site_count_moments": len(targets) - len(shapes), "realignment_demands": len(lower),
               "witness_sha256": sha256(args.witness.read_bytes()).hexdigest()}
    if args.verify is not None:
        saved = json.loads(args.verify.read_text())
        if any(saved[key] != value for key, value in summary.items()):
            raise ValueError("The recorded model does not match")
        certificate = saved["certificate"]
        if certificate["type"] == "basis":
            verified = verify_primal(certificate, data)
        elif certificate["type"] == "separator":
            verified = verify_dual(certificate, data)
        else:
            raise ValueError("Unknown certificate type")
        print(json.dumps({**summary, **verified, "verified": True}, sort_keys=True))
        return
    print(json.dumps(summary, sort_keys=True), flush=True)
    certificate, report = search(data, args.seconds, args.method)
    summary.update(status="inconclusive", **{key: value for key, value in report.items() if key != "status"})
    if certificate is not None:
        summary["status"] = report["status"]
    args.output.write_text(json.dumps({**summary, "certificate": certificate}, indent=2, sort_keys=True) + "\n")
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
