"""Audit Fourier energies with complementary Choi rank and eigenvalue bounds."""

import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from math import comb
from pathlib import Path

from three_copy_fine_budget import N, model
from three_copy_high_trivial import (
    LinearUpper, capped_squares, moment_values, recover, search, violation_report,
)
from three_copy_swap_compression import augment, identities
from three_copy_three_site_fourier import (
    cone_facets, cone_rays, cut_model, johnson_tables, prior_model,
)
from three_copy_two_site_fourier import extend


def projection_spectrum(n, k, j):
    """Return Choi trace, eigenvalue cap, and rank bound for the subset J."""
    d = 3**(n - k)
    split = k - j
    exponent = min(split, n - split)
    trace = Fraction(1, 3**min(j, n - j))
    cap = Fraction(1, d * 3**exponent)
    rank = min(d**2, 3**(2 * exponent))
    return trace, cap, rank


def residual_interval(trace, rank, lo, hi):
    """Bound the sum of squares for a padded list of real eigenvalues."""
    if not rank:
        if trace:
            raise ValueError("Nonzero residual trace on a zero-rank operator")
        return Fraction(0), Fraction(0)
    shifted = trace - rank * lo
    width = hi - lo
    if not 0 <= shifted <= rank * width:
        raise ValueError("Residual trace outside the available spectrum")
    lower = trace**2 / rank
    if not width:
        return lower, lower
    upper = capped_squares(shifted, width) + 2 * lo * trace - rank * lo**2
    return lower, upper


def spectral_intervals(n, k, j):
    """Bounds for total, cross, even-parity and odd-parity Fourier energies."""
    left, a, ra = projection_spectrum(n, k, j)
    right, b, rb = projection_spectrum(n, k, k - j)
    x, y = left - a, right - b
    rank = min(3**(2 * (n-k)) - 1, ra + rb - 2)
    lx, ux = residual_interval(x, ra - 1, 0, a)
    ly, uy = residual_interval(y, rb - 1, 0, b)
    total = max(a*a + lx, b*b + ly), min(a*a + ux, b*b + uy)
    overlap = (a*b + max(0, a*y + b*x - a*b*(3**(2*(n-k))-1)),
               min(total[1], a*b + min(a*y, b*x)))
    ep, E = residual_interval(x + y, rank, 0, a + b)
    op, O = residual_interval(x - y, rank, -b, a)
    even = (max((total[0] + overlap[0])/2, ((a+b)**2 + ep)/4),
            min((total[1] + overlap[1])/2, ((a+b)**2 + E)/4))
    odd = (max((total[0] - overlap[1])/2, ((a-b)**2 + op)/4),
           min((total[1] - overlap[0])/2, ((a-b)**2 + O)/4))
    result = {"total": total, "overlap": overlap, "even": even, "odd": odd}
    if any(lo > hi for lo, hi in result.values()):
        raise ValueError("The computed spectral intervals are inconsistent")
    return result


def parseval_intervals(k):
    totals = defaultdict(lambda: [Fraction(0), Fraction(0)])
    for j in range(k + 1):
        multiplicity = comb(k, j)
        for kind, (lo, hi) in spectral_intervals(N, k, j).items():
            totals[kind][0] += multiplicity * lo
            totals[kind][1] += multiplicity * hi
    return dict(totals)


def gram_model(data):
    rows, column = prior_model(data)
    tables = johnson_tables()
    normals = [cone_facets(cone_rays(table)) for table in tables]
    return extend(rows, column, cut_model(tables, normals, "three_site_inner"))


def attach(rows, column):
    """Express normalized Parseval energies in the original count columns."""
    terms = defaultdict(list)
    definitions = []
    for k in range(6, N + 1):
        available = [(i, row.ss, row.aa) for i, row in enumerate(rows)
                     if not isinstance(row, LinearUpper) and row.swap_shape is None and row.ss + row.aa == k]
        if len(available) != k + 1:
            raise ValueError("Missing an unconditional weight moment")
        scale = Fraction(comb(N, k), 6**k)
        for kind, (lo, hi) in parseval_intervals(k).items():
            for sign, bound in ((-1, lo), (1, hi)):
                index = len(rows) + len(definitions)
                definitions.append(LinearUpper("choi_" + kind, (k, "lower" if sign < 0 else "upper"),
                                               sign * scale * bound))
                for i, s, a in available:
                    parity = a % 2
                    if (kind == "even" and parity) or (kind == "odd" and not parity):
                        continue
                    factor = -1 if kind == "overlap" and parity else 1
                    terms[i].append((index, sign * factor * 2**s))

    def new_column(count):
        values = defaultdict(int)
        for i, coefficient in column(count):
            yield i, coefficient
            for index, factor in terms.get(i, ()):
                values[index] += factor * coefficient
        for i, value in values.items():
            if value:
                yield i, value

    return rows + definitions, new_column


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("previous_law", type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path)
    action.add_argument("--verify", type=Path)
    parser.add_argument("--seconds", type=float, default=155)
    parser.add_argument("--solver-tolerance", type=float, default=1e-8)
    args = parser.parse_args()
    if args.seconds <= 0 or args.solver_tolerance <= 0:
        parser.error("--seconds and --solver-tolerance must be positive")

    data = augment(model(args.witness))
    base_rows, base_column = gram_model(data)
    previous = json.loads(args.previous_law.read_text())["certificate"]
    weights, base_values = recover(previous, data, base_rows, base_column)
    if violation_report(base_rows, base_values)["total"]:
        raise ValueError("The previous law fails a preceding constraint")
    rows, column = attach(base_rows, base_column)
    values = moment_values(weights, rows, column)
    audit = violation_report(rows, values)
    summary = {
        "witness_sha256": sha256(args.witness.read_bytes()).hexdigest(),
        "previous_law_sha256": sha256(args.previous_law.read_bytes()).hexdigest(),
        "choi_rows": len(rows) - len(base_rows),
        "choi_intervals": {str(k): {kind: [str(value) for value in bounds]
                                    for kind, bounds in parseval_intervals(k).items()} for k in range(6, N + 1)},
        "previous_law_audit": audit,
    }
    if args.verify:
        saved = json.loads(args.verify.read_text())
        summary = json.loads(json.dumps(summary))
        if any(saved[key] != value for key, value in summary.items()):
            raise ValueError("The archived Choi audit failed to replay")
        if saved["status"] == "exact_feasible":
            checked, values = recover(saved["certificate"], data, rows, column)
            checks = identities(checked)
            if (violation_report(rows, values)["total"] or checks["forbidden_cells_with_positive_mass"]
                    or checks["antipodal_equalities_violated"]):
                raise ValueError("The recovered law fails a Fourier or compression check")
        elif saved["status"] != "inconclusive":
            raise ValueError("Unknown result status")
        print(json.dumps({**summary, "status": saved["status"], "verified": True}, sort_keys=True))
        return

    print(json.dumps(summary, sort_keys=True), flush=True)
    if audit["total"]:
        certificate, report = search(data, rows, column, args.seconds, condition_columns=True,
                                     solver_tolerance=args.solver_tolerance)
    else:
        certificate, report = previous, {"status": "exact_feasible", "reused_previous_law": True}
    saved = {**summary, "status": "inconclusive", **report, "certificate": certificate}
    args.output.write_text(json.dumps(saved, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in saved.items() if k != "certificate"}, sort_keys=True))


if __name__ == "__main__":
    main()
