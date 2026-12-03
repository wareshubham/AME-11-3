"""Search for a common-law Farkas certificate by pricing mass columns."""
import argparse
import json
from array import array
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack


def search(matrix, target, equalities, masses, active, replay, log, rounds, seconds):
    # Nonnegative dual variables represent y+, z, y- in that order.
    signed = hstack((matrix.T, -matrix[:equalities].T), format="csr")
    objective = np.r_[target, -target[:equalities]]
    unit_budget = csr_matrix(np.ones((1, len(objective))))
    for _ in range(rounds):
        inequalities = vstack((-signed[active], unit_budget), format="csr")
        fit = linprog(objective, A_ub=inequalities, b_ub=np.r_[np.zeros(len(active)), 1.],
                      A_eq=signed[masses:], b_eq=np.zeros(signed.shape[0]-masses),
                      method="highs-ds", options={"time_limit": seconds, "threads": 1})
        entry = {"active_masses": len(active), "solver": fit.message}
        log(entry)
        if not fit.success:
            return
        entry["target"] = float(fit.fun)
        coefficients = signed[:masses] @ fit.x
        entry["worst_column"] = float(min(coefficients))
        dual = fit.x[:len(target)].copy()
        dual[:equalities] -= fit.x[len(target):]
        if fit.fun < -1e-10:
            if min(coefficients) >= -1e-8:
                certificate = replay(dual)
                if certificate:
                    entry["certificate"] = certificate
                    log(None)
                    return
        log(None)
        coefficients[active] = np.inf
        fresh = np.argsort(coefficients, kind="stable")[:256]
        fresh = fresh[coefficients[fresh] < -1e-10]
        if not len(fresh) or fit.fun >= -1e-10:
            return
        active.extend(map(int, fresh))


def control():
    # x0 + x1 = 1; x0 <= 0. Without x1 the feasible model appears inconsistent.
    for rhs, expected in [(0, False), (-1, True)]:
        matrix = csr_matrix([[1., 1., 1.], [1., 0., 0.], [0., 0., 1.]])
        target = np.array([1., rhs, 0.])
        def replay(weights):
            y, z, w = [Fraction(float(v)).limit_denominator(100) for v in weights]
            assert z >= 0 and w >= 0 and y + w == 0
            return y >= 0 and y + z >= 0 and y + rhs*z < 0
        entries = []
        search(matrix, target, 1, 2, [0], replay,
               lambda e: entries.append(e) if e is not None else None, 4, 4)
        assert any(e.get("certificate") for e in entries) == expected
        if not expected:
            assert len(entries) == 2 and entries[0]["worst_column"] < 0


def run(path):
    from four_copy_common_law import CommonLaw, reconstruct_dual
    model = CommonLaw()
    rows = model.eq + model.ub
    ptr, ids, vals = array("i", [0]), array("i"), array("d")
    scales, targets = [], []
    for _, _, row, target in rows:
        items = [(j, float(c)*model.column_scales[j]) for j,c in row.items()]
        scale = max(abs(float(target)), max((abs(c) for _,c in items), default=0.)) or 1.
        scales.append(scale)
        targets.append(float(target)/scale)
        ids.extend(j for j,_ in items)
        vals.extend(c/scale for _,c in items)
        ptr.append(len(ids))
    matrix = csr_matrix((vals, ids, ptr), shape=(len(rows),len(model.column_scales)))
    def replay(dual):
        cert = reconstruct_dual(model, dual/np.asarray(scales))
        if cert:
            model.certificate_check(list(map(Fraction,cert["equalities"])),
                                    list(map(Fraction,cert["inequalities"])))
        return cert
    entries = []
    def log(entry):
        if entry is not None:
            entries.append(entry)
        path.write_text(json.dumps(entries)+"\n")
    active = sorted({min(model.eq[i][2]) for i in model.detail.shapes.values()})
    search(matrix, np.asarray(targets), len(model.eq), model.n, active, replay, log, 16, 120)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    control()
    if args.output:
        run(args.output)
