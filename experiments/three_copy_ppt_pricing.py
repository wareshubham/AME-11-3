"""Search for an exact extension passing the three-copy PPT product tests."""

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path

import numpy as np

from three_copy_coherences import (
    equations, marginal_counts, orbit_vector, pair_compositions, pair_counts, superposition,
)
from three_copy_ppt_screen import generator_terms, product_polynomial
from three_copy_relaxation import N

ROUNDING_SCALE = 2048


def sector_mask(word):
    return sum(1 << i for i, label in enumerate(label for label in word if label >= 2)
               if label == 2)


def key(parts):
    value = 0
    for part in parts:
        value = 12 * value + part
    return value


@dataclass
class Block:
    masks: tuple
    identifiers: tuple
    signs: tuple

    def matrix(self, costs):
        return sum(sign * costs[indices] for indices, sign in zip(self.identifiers, self.signs))

    def coefficients(self, vector, feature_count):
        support = np.flatnonzero(vector)
        reduced = vector[support]
        # At most 2**11 coefficients with magnitude <= ROUNDING_SCALE.
        # The sum of absolute contributions is bounded by 4*(2**11 * ROUNDING_SCALE)**2.
        outer = (reduced[:, None] * reduced[None, :]).ravel()
        coefficients = np.zeros(feature_count, dtype=np.int64)
        for indices, sign in zip(self.identifiers, self.signs):
            np.add.at(coefficients, indices[np.ix_(support, support)].ravel(), sign * outer)
        norm = 1 if len(self.identifiers) == 1 else 2
        return coefficients, norm * int(reduced @ reduced)


def full_pair_types():
    return [
        row for row in pair_compositions(N)
        if (row[2] + row[3] - row[4] - row[5]) % 3 == 0
        and (row[2] + row[4] - row[3] - row[5]) % 3 == 0
    ]


def build_model():
    counts = full_pair_types()
    keys = np.array([key(row) for row in counts], dtype=np.int64)
    assert np.all(keys[:-1] < keys[1:])
    blocks = {}
    for charges in range(N + 1):
        max_mask = (1 << charges) - 1
        populations = np.array([i.bit_count() for i in range(max_mask + 1)])
        masks = tuple(
            i for i in range(max_mask + 1)
            if (not charges or i & 1) and (2 * populations[i] - charges) % 3 == 0
        )
        if not masks:
            continue
        u = np.array(masks)[:, None]
        v = np.array(masks)[None, :]

        def identifiers(left, right, t, a):
            pp = populations[left & right]
            pm = populations[left & (max_mask ^ right)]
            mp = populations[(max_mask ^ left) & right]
            mm = charges - pp - pm - mp
            encoding = key((t, a, pp, pm, mp, mm))
            result = np.searchsorted(keys, encoding)
            assert np.array_equal(keys[result], encoding)
            return result

        for a in range(N - charges + 1):
            if not charges and a % 2:
                continue
            t = N - charges - a
            entries = (identifiers(u, v, t, a),)
            signs = (1,)
            if charges:
                entries += (
                    identifiers(u ^ max_mask, v ^ max_mask, t, a),
                    identifiers(u ^ max_mask, v, t, a),
                    identifiers(u, v ^ max_mask, t, a),
                )
                signs += (1, (-1)**a, (-1)**a)
            blocks[t, a, charges] = Block(masks, entries, signs)
    margins = tuple(zip(*(marginal_counts(row) for row in counts)))
    screens = tuple(zip(*(product_polynomial(row) for row in counts)))
    return blocks, margins, screens


def descriptor(generator):
    counts, sign = generator
    _, a, pp, pm, mp, mm = counts
    charges = pp + pm + mp + mm
    vector = superposition(counts, sign)
    coeffs = {
        sector_mask(word): value for word, value in vector
        if not charges or sector_mask(word) & 1
    }
    return (counts[0], a, charges), tuple(sorted(coeffs.items()))


def get_features(term, blocks, feature_count):
    block_key, coefficients = term
    block = blocks[block_key]
    position = {mask: i for i, mask in enumerate(block.masks)}
    vector = np.zeros(len(block.masks), dtype=np.int64)
    seen = set()
    for mask, value in coefficients:
        if mask in seen or type(value) is not int or not 0 < abs(value) <= ROUNDING_SCALE:
            raise ValueError("Invalid integer orbit coefficient")
        vector[position[mask]] = value
        seen.add(mask)
    if not seen:
        raise ValueError("Empty vector")
    raw, norm = block.coefficients(vector, feature_count)
    return raw, norm


def direct_features(term, feature_indices):
    (symmetric, antisymmetric, charges), coefficients = term
    prefix = (0,) * symmetric + (1,) * antisymmetric
    vector = {}
    for mask, coefficient in coefficients:
        word = prefix + tuple(2 if mask & (1 << i) else 3 for i in range(charges))
        for member, sign in orbit_vector(word, antisymmetric):
            if member in vector:
                raise ValueError("The orbit vectors overlap")
            vector[member] = coefficient * sign
    values = Counter()
    for row, left in vector.items():
        for col, right in vector.items():
            values[feature_indices[pair_counts(row, col)]] += left * right
    return [values[i] for i in range(len(feature_indices))], sum(c**2 for c in vector.values())


def weighted_features(certificate, model, independent=False):
    blocks, margins, _ = model
    feature_count = len(margins[0])
    feature_indices = {row: i for i, row in enumerate(full_pair_types())} if independent else None
    totals = [Fraction(0)] * feature_count
    normalization = Fraction(0)
    for entry in certificate["terms"]:
        weight = Fraction(entry["weight"])
        if weight <= 0:
            raise ValueError("Invalid mixing weight")
        term = (tuple(entry["block"]), tuple(tuple(pair) for pair in entry["coefficients"]))
        raw, norm = get_features(term, blocks, feature_count)
        if independent:
            direct, direct_norm = direct_features(term, feature_indices)
            if norm != direct_norm or raw.tolist() != direct:
                raise ValueError("The direct orbit expansion disagrees with the bit-mask model")
        normalization += weight
        scale = 4 * weight / norm
        for i in np.flatnonzero(raw):
            totals[i] += scale * int(raw[i])
    if normalization != 1:
        raise ValueError("Witness is not normalized")
    return totals


def verify(certificate, model, independent=False):
    _, margins, screens = model
    totals = weighted_features(certificate, model, independent)
    observed = [sum(a * b for a, b in zip(row, totals) if a and b) for row in margins]
    if observed != equations()[1]:
        raise ValueError("A five-site marginal equation failed")
    tests = [sum(a * b for a, b in zip(row, totals) if a and b) for row in screens]
    if min(tests) < 0:
        raise ValueError("A partial-transpose product expectation is negative")
    return {
        "verified": True, "marginal_equations": len(observed), "product_tests": len(tests),
        "zero_tests": sum(value == 0 for value in tests), "positive_generators": len(certificate["terms"]),
        "max_generator_orbits": max(len(entry["coefficients"]) for entry in certificate["terms"]),
    }


def normalized_rows(matrix):
    active = [i for i, row in enumerate(matrix) if any(row)]
    scales = [max(map(abs, matrix[i])) for i in active]
    floats = np.array([[value / scale for value in matrix[i]] for i, scale in zip(active, scales)])
    return active, scales, floats


def recover(primal, portfolio, raws, norms, model, eq_ids, screen_ids):
    from sympy import Matrix

    _, margins, screens = model
    targets = equations()[1]
    for threshold in (1e-8, 1e-10, 1e-12):
        support = [i for i, value in enumerate(primal.x) if value > threshold]
        active = [screen_ids[i] for i, slack in enumerate(primal.ineqlin.residual) if slack < threshold]
        used_rows = [margins[i] for i in eq_ids] + [screens[i] for i in active]
        sparse = [{int(j): int(raws[i][j]) for j in np.flatnonzero(raws[i])} for i in support]
        matrix = Matrix([[sum(row[j] * coef for j, coef in column.items()) for column in sparse]
                         for row in used_rows])
        rhs = Matrix([targets[i] for i in eq_ids] + [0] * len(active))
        try:
            weights, parameters = matrix.gauss_jordan_solve(rhs)
        except ValueError:
            continue
        if len(parameters) or any(weight < 0 for weight in weights):
            continue
        terms = []
        for index, weight in zip(support, weights):
            if weight:
                block, coefficients = portfolio[index]
                terms.append({"block": block, "coefficients": coefficients,
                              "weight": str(weight * norms[index] / 4)})
        certificate = {"terms": terms}
        try:
            return certificate, verify(certificate, model)
        except ValueError:
            continue
    return None, {"exact_recovery": False}


def find(model, iterations):
    from scipy.linalg import eigh
    from scipy.optimize import linprog

    blocks, margins, screens = model
    target = equations()[1]
    eq_ids, scales, marg = normalized_rows(margins)
    screen_ids, _, screen = normalized_rows(screens)
    rhs = np.array([float(target[i]) / scale for i, scale in zip(eq_ids, scales)])
    m = len(eq_ids)
    feature_count = len(margins[0])
    portfolio, all_terms, raw_columns, norms = [], set(), [], []
    columns_a, columns_b = [], []

    def add(term):
        if term in all_terms:
            return False
        all_terms.add(term)
        raw, norm = get_features(term, blocks, feature_count)
        portfolio.append(term)
        raw_columns.append(raw)
        norms.append(norm)
        normalized_coefficients = raw * (4 / norm)
        columns_a.append(marg @ normalized_coefficients)
        columns_b.append(screen @ normalized_coefficients)
        return True

    for generator in generator_terms():
        add(descriptor(generator))

    for iteration in range(iterations + 1):
        a = np.array(columns_a).T
        b = np.array(columns_b).T
        primal = linprog(np.zeros(len(portfolio)), A_eq=a, b_eq=rhs,
                         A_ub=-b, b_ub=np.zeros(len(screen_ids)), method="highs")
        if primal.success:
            certificate, status = recover(primal, portfolio, raw_columns, norms, model, eq_ids, screen_ids)
            return certificate, {**status, "iterations": iteration, "columns": len(portfolio)}
        if iteration == iterations:
            return None, {"pricing_limit": iterations, "columns": len(portfolio)}
        dual = linprog(
            np.concatenate((rhs, np.zeros(len(screen_ids)))), A_ub=np.column_stack((-a.T, b.T)),
            b_ub=np.zeros(len(portfolio)), bounds=[(-1, 1)] * m + [(0, 1)] * len(screen_ids),
            method="highs",
        )
        if not dual.success or dual.fun >= -1e-9:
            return None, {"no_numerical_dual": True, "columns": len(portfolio), "iterations": iteration}
        costs = marg.T @ dual.x[:m] - screen.T @ dual.x[m:]
        added = 0
        minimum = 0.0
        for name, block in blocks.items():
            operator = block.matrix(costs)
            operator = (operator + operator.T) / 2
            eigenvalues, eigenvectors = eigh(operator, subset_by_index=(0, min(2, len(operator) - 1)))
            minimum = min(minimum, float(eigenvalues[0]))
            for eig, direction in zip(eigenvalues, eigenvectors.T):
                if eig >= -1e-8:
                    continue
                direction = np.rint(direction * (ROUNDING_SCALE / max(abs(direction)))).astype(int)
                first = direction[np.flatnonzero(direction)[0]]
                if first < 0:
                    direction = -direction
                if direction @ operator @ direction >= 0:
                    continue
                coefficients = tuple((mask, int(value)) for mask, value in zip(block.masks, direction) if value)
                added += add((name, coefficients))
        print(json.dumps({"iteration": iteration, "dual": float(dual.fun), "new_columns": added,
                          "minimum_block_eigenvalue": minimum}), flush=True)
        if not added:
            return None, {"pricing_stalled": True, "columns": len(portfolio), "iterations": iteration}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--find", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--iterations", type=int, default=30)
    args = parser.parse_args()
    model = build_model()
    if args.verify:
        result = verify(json.loads(args.verify.read_text()), model, independent=True)
        print(json.dumps({**result, "direct_orbit_expansion": True}, sort_keys=True))
        return 0
    certificate, status = find(model, args.iterations)
    print(json.dumps(status, sort_keys=True))
    if certificate is None:
        return 1
    args.find.write_text(json.dumps(certificate, separators=(",", ":")) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
