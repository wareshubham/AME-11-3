"""Test the cap endpoint in the product-anchored two-copy relaxation."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, factorial
from pathlib import Path
import json


# Local intertwiners, in order: 00, four matrix units on the two
# single-excitation copies of C^2, twice Sym^2, twice wedge^2.
LOCAL = 7
TRANSPOSE = (0, 1, 3, 2, 4, 5, 6)
RIGHT_SWAP = (0, 2, 1, 4, 3, 5, 6)


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, parts - 1):
            yield (first,) + tail


def multinomial(counts):
    value = factorial(sum(counts))
    for count in counts:
        value //= factorial(count)
    return value


def add(row, index, coefficient):
    value = row.get(index, 0) + coefficient
    if value:
        row[index] = value
    else:
        row.pop(index, None)


def subtract_multiple(row, other, scale):
    for index, coefficient in other.items():
        add(row, index, -scale * coefficient)


def excitation_counts(count):
    _, a, b, c, d, symmetric, antisymmetric = count
    both = symmetric + antisymmetric
    return a + b + both, c + d + both, a + c + both, b + d + both


def variable_orbit(start):
    """Find equal or opposite coefficients under transpose and right swap."""
    orbit = {start: 1}
    pending = [start]
    vanishes = False
    while pending:
        count = pending.pop()
        for permutation, sign in ((TRANSPOSE, 1), (RIGHT_SWAP, (-1) ** count[6])):
            target = tuple(count[i] for i in permutation)
            target_sign = orbit[count] * sign
            if target not in orbit:
                orbit[target] = target_sign
                pending.append(target)
            elif orbit[target] != target_sign:
                vanishes = True
    return orbit, vanishes


def model_variables(n, allowed):
    lookup = {}
    representatives = []
    for count in compositions(n, LOCAL):
        if count in lookup:
            continue
        orbit, vanishes = variable_orbit(count)
        if vanishes or any(weight not in allowed for weight in excitation_counts(count)):
            lookup.update({key: None for key in orbit})
        else:
            i = len(representatives)
            representatives.append(count)
            lookup.update({key: (i, sign) for key, sign in orbit.items()})
    return representatives, lookup


def insert_count(row, lookup, count, coefficient):
    mapping = lookup[count]
    if mapping is not None:
        index, sign = mapping
        add(row, index, sign * coefficient)


def partial_trace_row(lookup, kept, zeros, excited):
    """Coefficient of one ordered kept pattern and one discarded pattern."""
    row = {}
    for shifted_zero in range(zeros + 1):
        zero_factor = comb(zeros, shifted_zero) * 2 ** shifted_zero
        for excited_types in compositions(excited, 3):
            # Tr_1 on local E11, 2P_sym, 2P_alt gives P_exc, 3P_exc, P_exc.
            excited_factor = multinomial(excited_types) * 3 ** excited_types[1]
            discarded = (zeros - shifted_zero, shifted_zero, 0, 0) + excited_types
            count = tuple(a + b for a, b in zip(kept, discarded))
            insert_count(row, lookup, count, zero_factor * excited_factor)
    return row


def equations(n, k, sigma, lookup):
    rows = []
    for kept_sites in (0, k):
        for kept in compositions(kept_sites, LOCAL):
            for excited in range(n - kept_sites + 1):
                row = partial_trace_row(lookup, kept, n - kept_sites - excited, excited)
                rhs = Fraction()
                if not (kept[2] or kept[3]):
                    weight = excited + sum(kept[4:])
                    rhs = sigma[weight] / (3 ** kept_sites * 2 ** sum(kept[5:]))
                rows.append((row, rhs))
    # Contract the entire first copy against the anchored product outcome.
    for weight in range(n + 1):
        row = {}
        insert_count(row, lookup, (n - weight, 0, 0, 0, weight, 0, 0), 1)
        rows.append((row, sigma[0] * sigma[weight]))
    return rows


def spin_rows(n, lookup):
    """PSD blocks as rational congruences with unnormalized spin vectors."""
    for zero, singles, sym, alt in compositions(n, 4):
        for singlets in range(singles // 2 + 1):
            residual = singles - 2 * singlets
            size = residual + 1
            entries = []
            for col in range(size):
                for row in range(col + 1):
                    form = {}
                    for common in range(max(0, row + col - residual), min(row, col) + 1):
                        residual_counts = (
                            residual - row - col + common, col - common, row - common, common,
                        )
                        factor = multinomial(residual_counts) * 2 ** singlets
                        # Each fixed singlet pair contributes
                        # 2 z00 z11 - 2 z01 z10 to the count polynomial.
                        for crossed in range(singlets + 1):
                            direct = singlets - crossed
                            shifted = (direct, crossed, crossed, direct)
                            singles_count = tuple(a + b for a, b in zip(residual_counts, shifted))
                            insert_count(form, lookup, (zero,) + singles_count + (sym, alt),
                                         factor * (-1) ** crossed * comb(singlets, crossed))
                    entries.append(form)
            if any(entries):
                yield (zero, singles, sym, alt, singlets), size, entries


def evaluate(row, vector):
    return sum(coefficient * vector[i] for i, coefficient in row.items())


def check_psd(matrix):
    while matrix:
        pivot = next((i for i in range(len(matrix)) if matrix[i][i] != 0), None)
        if pivot is None:
            return not any(any(row) for row in matrix)
        value = matrix[pivot][pivot]
        if value < 0:
            return False
        remaining = [i for i in range(len(matrix)) if i != pivot]
        matrix = [
            [matrix[i][j] - matrix[i][pivot] * matrix[pivot][j] / value for j in remaining]
            for i in remaining
        ]
    return True


def verify(rows, blocks, vector):
    for i, (row, rhs) in enumerate(rows):
        if evaluate(row, vector) != rhs:
            return {"verified": False, "failed_equation": i}
    for name, size, entries in blocks:
        matrix = [[Fraction() for _ in range(size)] for _ in range(size)]
        values = iter(entries)
        for col in range(size):
            for row in range(col + 1):
                matrix[col][row] = matrix[row][col] = evaluate(next(values), vector)
        if not check_psd(matrix):
            return {"verified": False, "failed_block": name}
    return {"verified": True, "equations": len(rows), "psd_blocks": len(blocks)}


def local_twirl(a, b, c, d):
    """Coefficients of the local twirl of |a,b><c,d|."""
    if not any((a, b, c, d)):
        return [(0, Fraction(1))]
    if (a == 0) != (b == 0) and (c == 0) != (d == 0):
        if max(a, b) == max(c, d):
            return [(1 + 2 * (a == 0) + (c == 0), Fraction(1, 2))]
    if all((a, b, c, d)):
        direct = int(a == c and b == d)
        swapped = int(a == d and b == c)
        return [(5, Fraction(direct + swapped, 12)), (6, Fraction(direct - swapped, 4))]
    return []


def ghz_coordinates():
    sigma = [Fraction(1, 3), Fraction(), Fraction(), Fraction(1, 12)]
    reps, lookup = model_variables(3, {0, 3})
    coefficients = defaultdict(Fraction)
    # Each of the 81 GHZ two-copy matrix units repeats its local labels three
    # times. The orbit average represents each ordered pattern once.
    for a, b, c, d in product(range(3), repeat=4):
        options = local_twirl(a, b, c, d)
        for terms in product(options, repeat=3):
            count = tuple(sum(index == i for index, _ in terms) for i in range(LOCAL))
            weight = Fraction(1, 9 * multinomial(count))
            for _, factor in terms:
                weight *= factor
            coefficients[count] += weight
    vector = [coefficients[count] for count in reps]
    for count, mapping in lookup.items():
        value = Fraction() if mapping is None else vector[mapping[0]] * mapping[1]
        if coefficients[count] != value:
            raise ValueError("GHZ twirl failed its coordinate symmetry check")
    return lookup, sigma, vector


def ghz_control():
    lookup, sigma, vector = ghz_coordinates()
    return verify(equations(3, 1, sigma, lookup), list(spin_rows(3, lookup)), vector)


def endpoint_coordinates():
    masses = {0: 1, 5: 132, 6: 132, 8: 330, 9: 110, 11: 24}
    sigma = [Fraction(masses.get(w, 0), 729 * comb(11, w) * 2 ** w) for w in range(12)]
    if any(sum(comb(6, rest) * 2 ** rest * sigma[kept + rest] for rest in range(7))
           != Fraction(1, 243) for kept in range(6)):
        raise ValueError("Radial one-copy endpoint fails its five-site marginals")
    reps, lookup = model_variables(11, masses)
    return reps, lookup, sigma


def endpoint_model():
    reps, lookup, sigma = endpoint_coordinates()
    return reps, equations(11, 5, sigma, lookup), list(spin_rows(11, lookup))


def check_interval_endpoint(vector):
    """Verify the variable-anchor inequalities on the fixed endpoint."""
    _, lookup, sigma = endpoint_coordinates()

    def coefficient(count):
        entry = lookup[count]
        return Fraction() if entry is None else vector[entry[0]] * entry[1]

    lower, upper = Fraction(1, 3 ** 10), Fraction(1, 729)
    p = sigma[0]
    a0 = coefficient((11, 0, 0, 0, 0, 0, 0))
    if not (lower <= p <= upper and p ** 2 <= a0 <= (lower + upper) * p - lower * upper):
        raise ValueError("Endpoint fails the product-overlap interval constraints")
    if sigma[1] or comb(11, 2) * 4 * sigma[2] > 11 * p:
        raise ValueError("Endpoint fails the derivative constraints")
    checked = 0
    for nn, xn, ny, same, different in compositions(11, 5):
        y_weight = ny + same + different
        anchored = coefficient((11 - y_weight, 0, 0, 0, y_weight, 0, 0))
        diagonal = 2 ** same * sum(
            comb(different, j) * coefficient((nn, xn, 0, 0, ny, same + j, different - j))
            for j in range(different + 1)
        )
        if not 0 <= diagonal <= anchored == p * sigma[y_weight]:
            raise ValueError("Endpoint fails a computational product-maximality inequality")
        checked += 1
    return {"p": str(p), "anchor_two_copy_weight": str(a0), "shell_one_mass": "0",
            "shell_two_mass": "0", "computational_maximality_orbits": checked}


def check_low_rank_minors(blocks, vector):
    """Cross-check PSD by exact rank and all potentially nonzero minors."""
    from sympy import Matrix
    from sympy.polys.matrices import DomainMatrix

    checked, largest_rank = 0, 0
    for name, size, entries in blocks:
        matrix = Matrix.zeros(size)
        for (i, j), form in zip(triangular_positions(size), entries):
            matrix[i, j] = matrix[j, i] = evaluate(form, vector)
        rank = DomainMatrix.from_Matrix(matrix).rank()
        largest_rank = max(largest_rank, rank)
        if rank > 2:
            raise ValueError(f"Unexpected rank for the cross-check at {name}: {rank}")
        for i in range(size):
            if matrix[i, i] < 0:
                raise ValueError(f"Negative diagonal at {name}: {i}")
            checked += 1
            for j in range(i):
                if matrix[i, i] * matrix[j, j] < matrix[i, j] ** 2:
                    raise ValueError(f"Negative minor at {name}: {i}, {j}")
                checked += 1
    return {"matrix_blocks": len(blocks), "largest_rank": largest_rank,
            "nontrivial_principal_minors_checked": checked}


def eliminate(width, rows):
    """Find an exact affine solution or a sparse inconsistent row combination."""
    pivots = {}
    for i in sorted(range(len(rows)), key=lambda i: len(rows[i][0])):
        coeffs, rhs = rows[i]
        remaining = {j: Fraction(value) for j, value in coeffs.items()}
        combination = {i: Fraction(1)}
        while remaining:
            j = min(remaining)
            factor = remaining[j]
            if j not in pivots:
                pivots[j] = (
                    {k: v / factor for k, v in remaining.items()},
                    rhs / factor,
                    {k: v / factor for k, v in combination.items()},
                )
                break
            row, value, source = pivots[j]
            subtract_multiple(remaining, row, factor)
            subtract_multiple(combination, source, factor)
            rhs -= factor * value
        else:
            if rhs != 0:
                return None, {i: value / rhs for i, value in combination.items()}
    affine = {j: (Fraction(), {j: Fraction(1)}) for j in range(width) if j not in pivots}
    for j in sorted(pivots, reverse=True):
        row, constant, _ = pivots[j]
        coefficients = {}
        for k, multiplier in row.items():
            if k != j:
                value, form = affine[k]
                constant -= multiplier * value
                subtract_multiple(coefficients, form, multiplier)
        affine[j] = (constant, coefficients)
    return affine, None


def check_inconsistent_equations(rows, certificate):
    total, rhs = {}, Fraction()
    for i, coefficient in certificate.items():
        row, value = rows[i]
        subtract_multiple(total, row, -coefficient)
        rhs += coefficient * value
    return not total and rhs == 1


def substitute(form, affine):
    constant = Fraction()
    coefficients = {}
    for i, scale in form.items():
        value, row = affine[i]
        constant += scale * value
        subtract_multiple(coefficients, row, -scale)
    return constant, coefficients


def triangular_positions(size):
    for col in range(size):
        for row in range(col + 1):
            yield row, col


def reduce_face(width, rows, blocks):
    """A zero diagonal in a PSD matrix forces every entry in its row to vanish."""
    effective_rows = list(rows)
    while True:
        affine, contradiction = eliminate(width, effective_rows)
        if affine is None:
            return effective_rows, None, contradiction
        new_rows = []
        for _, size, entries in blocks:
            transformed = [substitute(form, affine) for form in entries]
            zeros = {
                row for (row, col), (value, form) in zip(triangular_positions(size), transformed)
                if row == col and not value and not form
            }
            for (row, col), original, (value, form) in zip(
                triangular_positions(size), entries, transformed,
            ):
                if row != col and (row in zeros or col in zeros) and (value or form):
                    new_rows.append((original, Fraction()))
        if not new_rows:
            return effective_rows, affine, None
        # Distinct blocks can force the same equation.
        distinct = {tuple(sorted(form.items())) for form, _ in new_rows}
        effective_rows.extend((dict(form), Fraction()) for form in sorted(distinct))


def common_kernel_complement(size, affine_entries):
    """Choose coordinate vectors complementary to the exact joint kernel."""
    stacked = defaultdict(dict)
    for (row, col), (value, coefficients) in zip(triangular_positions(size), affine_entries):
        for variable, coefficient in [(-1, value), *coefficients.items()]:
            if coefficient:
                stacked[variable, row][col] = coefficient
                stacked[variable, col][row] = coefficient
    pivots = {}
    for row in stacked.values():
        remaining = dict(row)
        while remaining:
            j = min(remaining)
            factor = remaining[j]
            if j not in pivots:
                pivots[j] = {k: v / factor for k, v in remaining.items()}
                break
            subtract_multiple(remaining, pivots[j], factor)
    return sorted(pivots)


def solve_psd(width, rows, blocks, affine, seconds):
    import clarabel
    import numpy as np
    from scipy.sparse import csc_matrix

    free = sorted({j for _, form in affine.values() for j in form})
    free_index = {j: i for i, j in enumerate(free)}
    if not free:
        vector = [affine[j][0] for j in range(width)]
        status = verify(rows, blocks, vector)
        return status, vector if status["verified"] else None
    scale = 9 ** 11
    cones, rhs, ii, jj, data = [], [], [], [], []
    retained = []
    for name, size, entries in blocks:
        transformed = [substitute(form, affine) for form in entries]
        complement = common_kernel_complement(size, transformed)
        if not complement:
            continue
        retained.append(len(complement))
        cones.append(clarabel.PSDTriangleConeT(len(complement)))
        residual = size - 1
        singlets = name[-1]
        norms = [2 ** singlets * comb(residual, i) for i in range(size)]
        allowed = set(complement)
        for (row, col), (constant, form) in zip(triangular_positions(size), transformed):
            if row not in allowed or col not in allowed:
                continue
            entry = len(rhs)
            svec = (1 if col == row else 2 ** 0.5) / (norms[row] * norms[col]) ** 0.5
            rhs.append(float(constant * scale) * svec)
            for j, value in form.items():
                ii.append(entry)
                jj.append(free_index[j])
                data.append(-float(value) * svec)
            if row == col:
                ii.append(entry)
                jj.append(len(free))
                data.append(1.0)
    count = len(free) + 1
    matrix = csc_matrix((data, (ii, jj)), shape=(len(rhs), count))
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.time_limit = seconds
    settings.max_iter = 150
    settings.max_threads = 1
    settings.tol_feas = 1e-12
    settings.tol_gap_abs = 1e-12
    settings.tol_gap_rel = 1e-12
    objective = np.r_[np.zeros(len(free)), -1.0]
    solver = clarabel.DefaultSolver(csc_matrix((count, count)), objective,
                                    matrix, np.asarray(rhs), cones, settings)
    solution = solver.solve()
    status = {"verified": False, "solver_status": str(solution.status), "iterations": solution.iterations,
              "compressed_blocks": len(retained), "largest_compressed_block": max(retained),
              "removed_kernel_dimensions": sum(size for _, size, _ in blocks) - sum(retained),
              "primal_residual": solution.r_prim, "dual_residual": solution.r_dual}
    if str(solution.status) not in {"Solved", "AlmostSolved"}:
        return status, None
    status["scaled_margin"] = solution.x[-1]
    if solution.x[-1] < -1e-10:
        return status, None
    slack = np.asarray(rhs) - matrix @ np.asarray(solution.x)
    status["minimum_solver_diagonal_slack"] = min(
        slack[i] for i, j, value in zip(ii, jj, data) if j == len(free) and value == 1.0
    )
    for denominator in (10 ** 6, 10 ** 9, 10 ** 12, 10 ** 15):
        point = {j: Fraction(round(solution.x[i] * denominator), denominator * scale)
                 for i, j in enumerate(free)}
        vector = [constant + sum(value * point[j] for j, value in row.items())
                  for constant, row in (affine[i] for i in range(width))]
        exact = verify(rows, blocks, vector)
        if exact["verified"]:
            return {**status, **exact}, vector
    failed = next((entries for name, _, entries in blocks if name == exact.get("failed_block")), ())
    values = [float(evaluate(row, vector) * scale) for row in failed]
    return {**status, "last_rational_check": exact, "scaled_failed_block_entries": values}, None


def endpoint(seconds):
    reps, rows, blocks = endpoint_model()
    summary = {"variables": len(reps), "equations": len(rows), "psd_blocks": len(blocks),
               "largest_block": max(size for _, size, _ in blocks)}
    effective_rows, affine, contradiction = reduce_face(len(reps), rows, blocks)
    summary["facial_equations"] = len(effective_rows) - len(rows)
    if contradiction is not None:
        if not check_inconsistent_equations(effective_rows, contradiction):
            raise ValueError("Invalid affine inconsistency certificate")
        cert = {"type": "equations", "multipliers": {str(i): str(v) for i, v in contradiction.items()}}
        return {**summary, "status": "proven_infeasible", "certificate": cert}
    summary["free_variables"] = len({i for _, form in affine.values() for i in form})
    status, vector = solve_psd(len(reps), rows, blocks, affine, seconds)
    if vector is None:
        return {**summary, "status": "inconclusive", "solver": status}
    return {**summary, "status": "exact_feasible", "solver": status,
            "certificate": {"type": "weights", "weights": [str(v) for v in vector]}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=float, default=150)
    parser.add_argument("--check-minors", action="store_true")
    args = parser.parse_args()
    control = ghz_control()
    if not control["verified"]:
        raise SystemExit(f"GHZ exact control failed: {control}")
    if args.verify:
        reps, rows, blocks = endpoint_model()
        certificate = json.loads(args.verify.read_text())["endpoint"]["certificate"]
        summary = {"ghz": control}
        if certificate["type"] == "equations":
            effective_rows, _, _ = reduce_face(len(reps), rows, blocks)
            if any(not 0 <= int(i) < len(effective_rows) for i in certificate["multipliers"]):
                raise ValueError("Certificate names an invalid equation")
            verified = check_inconsistent_equations(
                effective_rows, {int(i): Fraction(v) for i, v in certificate["multipliers"].items()},
            )
        elif certificate["type"] == "weights":
            vector = list(map(Fraction, certificate["weights"]))
            verified = len(vector) == len(reps) and verify(rows, blocks, vector)["verified"]
            if verified:
                summary["interval_endpoint"] = check_interval_endpoint(vector)
                if args.check_minors:
                    summary["independent_psd"] = check_low_rank_minors(blocks, vector)
        else:
            raise ValueError("Unknown certificate type")
        print(json.dumps({**summary, "endpoint_verified": verified}, sort_keys=True))
        return 0 if verified else 1
    result = {"ghz": control, "endpoint": endpoint(args.seconds)}
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({**result, "endpoint": {k: v for k, v in result["endpoint"].items() if k != "certificate"}},
                     sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
