"""Reconstruct the archived endpoint LP and check exact primal and dual data."""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "experiments"), str(ROOT / "handovers/four-copy-haar-search")]

from coupling import additional_rows
from four_copy_conditional_moment import conditional_moment_bounds
from four_copy_harmonic_lift import (
    AggregateModel, AntisymmetricReferenceModel, build_model, master_terms,
    quotient, replay, test_model,
)
from four_copy_outer_fourth import outer_fourth_aggregate_bounds, outer_fourth_aggregate_cell
from four_copy_postselection import make_bounds, recover
from four_copy_reference_spectral import strengthen_reference_bounds

ARCHIVE = ROOT / "experiments/four-copy-outer-fourth-retry-2026-12-01/result.json"
LIMIT = Q(1, 3) - Q(101, 19315271749158)


def frozen():
    report = json.loads(ARCHIVE.read_text())
    base = build_model(11)
    detailed = AntisymmetricReferenceModel(quotient(base))
    model = AggregateModel(detailed)
    eq, bounds, blocks = test_model(11, 5, Q(1, 729), pair_exchange=True, flat=True)
    haar = [*conditional_moment_bounds(11, 5, Q(1, 729)), *additional_rows()]
    if (len(model.cells), len(detailed.cells), len(haar)) != (753, 10282, 27):
        raise ValueError("Unexpected frozen model dimensions")
    bounds = [*bounds, *haar, *outer_fourth_aggregate_bounds()]
    _, cuts, _, _ = replay(base, detailed, model, eq, bounds, blocks, report)
    if len(cuts) != 3 or len(report["rounds"][-1]["cuts"]) != 630:
        raise ValueError("Incomplete cut archive")
    bounds = strengthen_reference_bounds(bounds)
    for i, record in enumerate(report["rounds"]):
        current = make_bounds(bounds, blocks, record["cuts"]) + cuts[:i]
        masses = recover(model, record["aggregate_basis"], eq, current, terms=master_terms)
        moment = sum(243**2 * outer_fourth_aggregate_cell(count) * mass for count, mass in masses.items())
        if moment != Q(1, 3):
            raise ValueError("Archived basis objective differs from one third")
    return model, eq, make_bounds(bounds, blocks, report["rounds"][-1]["cuts"]) + cuts


def raw_rows(model, eq, bounds):
    """Expand columns in physical units, independently of numerical scaling."""
    base = [[0] * len(model.cells) for _ in model.targets]
    features = []
    objective = []
    for j, count in enumerate(model.cells):
        for i, coefficient in model.equalities(count):
            base[i][j] += coefficient
        features.append(dict(master_terms(count)))
        objective.append(243**2 * outer_fourth_aggregate_cell(count))
    if any(sum(row[j] for row in base[:len(model.shapes)]) != 1
           for j in range(len(model.cells))) or sum(model.targets[:len(model.shapes)]) != 1:
        raise ValueError("Mass normalization unavailable")
    if any(cap < 1 for cap in model.caps):
        raise ValueError("Unexpected aggregate cap rows")
    extra = [[sum(weight * feature.get(key, 0) for key, weight in row.coefficients.items())
              for feature in features] for row in [*eq, *bounds]]
    split = len(eq)
    return (base + extra[:split], [*model.targets, *(row.rhs for row in eq)],
            extra[split:], [row.rhs for row in bounds], objective)


def digest(rows):
    return hashlib.sha256(json.dumps(rows, default=str, separators=(",", ":")).encode()).hexdigest()


def dot(row, vector):
    return sum(a * b for a, b in zip(row, vector, strict=True) if a and b)


def primal_value(rows, x):
    a, b, d, e, c = rows
    if len(x) != len(c) or min(x) < 0 or sum(x) != 1:
        raise ValueError("Invalid masses")
    if any(dot(row, x) != rhs for row, rhs in zip(a, b, strict=True)):
        raise ValueError("Primal equality failed")
    if any(dot(row, x) > rhs for row, rhs in zip(d, e, strict=True)):
        raise ValueError("Primal inequality failed")
    return dot(c, x)


def dual_value(rows, y, z):
    a, b, d, e, c = rows
    if len(y) != len(a) or len(z) != len(d) or any(value < 0 for value in z):
        raise ValueError("Invalid dual dimensions or inequality multiplier sign")
    active = [(row, -w) for row, w in zip(a, y) if w]
    active += [(row, w) for row, w in zip(d, z) if w]
    residual = min(cost + sum(row[j] * w for row, w in active if row[j])
                   for j, cost in enumerate(c))
    return dot(b, y) - dot(e, z) + residual


def verify(rows, certificate):
    if digest(rows) != certificate["model_sha256"]:
        raise ValueError("Frozen row hash mismatch")
    lower = upper = None
    if "primal" in certificate:
        x = list(map(Q, certificate["primal"]))
        upper = primal_value(rows, x)
        x[next(i for i, value in enumerate(x) if value)] += 1
        reject(primal_value, rows, x)
    if "dual" in certificate:
        y, z = (list(map(Q, certificate["dual"][key])) for key in ("y", "z"))
        lower = dual_value(rows, y, z)
        z[0] = -1
        reject(dual_value, rows, y, z)
    if lower is not None and upper is not None and lower > upper:
        raise ValueError("Inconsistent exact bounds")
    return {"lower": str(lower), "upper": str(upper), "exact_minimum":
            str(upper) if upper is not None and lower == upper else None,
            "lower_at_least_physical_limit": lower is not None and lower >= LIMIT,
            "primal_below_physical_limit": upper is not None and upper < LIMIT}


def reject(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise ValueError("Corruption control was accepted")


if __name__ == "__main__":
    toy = ([[1, 1]], [1], [[0, 0]], [0], [1, 2])
    if primal_value(toy, [1, 0]) != 1 or dual_value(toy, [1], [0]) != 1:
        raise ValueError("Incorrect simplex control")
    reject(primal_value, toy, [2, 0])
    reject(dual_value, toy, [1], [-1])
    print(json.dumps(verify(raw_rows(*frozen()), json.loads(Path(sys.argv[1]).read_text())), indent=2))
