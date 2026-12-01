"""Bound the frozen outer fourth moment using a HiGHS solution and rational replay."""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from check_endpoint import digest, dual_value, frozen, primal_value, raw_rows, verify
from four_copy_harmonic_lift import master_terms
from four_copy_postselection import exact_equation_basis, scaled_matrices


def basis(rows, eq, ub, fit):
    import numpy as np
    from flint import fmpq_mat
    from scipy.linalg import qr
    from scipy.sparse import vstack

    a, b, d, e, c = rows
    support = np.flatnonzero(fit.x > 0).tolist()
    active = np.flatnonzero(abs(fit.ineqlin.residual) < 1e-8).tolist()
    choices = vstack((eq, ub[active]))[:, support].toarray()
    _, _, order = qr(choices.T, mode="economic", pivoting=True)
    indices = [int(i) if i < len(a) else len(a) + active[i-len(a)]
               for i in order[:len(support)]]
    all_rows = a + d
    all_rhs = b + e
    square = fmpq_mat(len(support), len(support),
                      [str(all_rows[i][j]) for i in indices for j in support])
    primal = square.solve(fmpq_mat(len(support), 1, [str(all_rhs[i]) for i in indices]))
    dual = square.transpose().solve(fmpq_mat(len(support), 1, [str(c[j]) for j in support]))
    x = [Q(0)] * len(c)
    multipliers = [Q(0)] * len(all_rows)
    for k, (i, j) in enumerate(zip(indices, support, strict=True)):
        x[j] = Q(str(primal[k, 0]))
        multipliers[i] = Q(str(dual[k, 0]))
    return x, multipliers[:len(a)], [-w for w in multipliers[len(a):]]


def main():
    import numpy as np
    from scipy.optimize import linprog

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("method", choices=("highs-ds", "highs-ipm"))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    model, equalities, inequalities = frozen()
    rows = raw_rows(model, equalities, inequalities)
    eq, ub, b, e, caps, eq_scale, ub_scale = scaled_matrices(
        model, equalities, inequalities, terms=master_terms
    )
    if caps:
        raise ValueError("Unexpected aggregate projection caps")
    upper = next(i for i, row in enumerate(inequalities) if row.family == "balanced_outer_fourth_upper")
    c = ub.getrow(upper).toarray().ravel() / ub_scale[upper]
    retained = exact_equation_basis(model, equalities, master_terms)
    fit = linprog(c, A_eq=eq[retained], b_eq=b[retained], A_ub=ub, b_ub=e,
                  bounds=(0, None), method=args.method,
                  options={"threads": 1, "time_limit": 300, "disp": True,
                           "small_matrix_value": 1e-12, "primal_feasibility_tolerance": 1e-9,
                           "dual_feasibility_tolerance": 1e-9})
    report = {"method": args.method, "status": int(fit.status), "message": fit.message,
              "model_sha256": digest(rows), "floating_objective": fit.fun}
    if fit.success:
        y = [Q(0)] * len(b)
        for i, w in zip(retained, fit.eqlin.marginals, strict=True):
            y[i] = Q(float(w * eq_scale[i])).limit_denominator(10**12)
        z = [Q(float(max(0, -w * s))).limit_denominator(10**12)
             for w, s in zip(fit.ineqlin.marginals, ub_scale, strict=True)]
        try:
            x, exact_y, exact_z = basis(rows, eq, ub, fit)
            try:
                primal_value(rows, x)
                report["primal"] = list(map(str, x))
            except ValueError as error:
                report["primal_recovery_error"] = str(error)
            if all(w >= 0 for w in exact_z) and dual_value(rows, exact_y, exact_z) >= dual_value(rows, y, z):
                y, z = exact_y, exact_z
        except (ValueError, ZeroDivisionError) as error:
            report["basis_error"] = str(error)
        report["dual"] = {"y": list(map(str, y)), "z": list(map(str, z))}
    report["exact"] = verify(rows, report)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["exact"], indent=2), flush=True)


if __name__ == "__main__":
    main()
