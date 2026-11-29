"""Generate and verify exact infeasibility of the joint-cap Weyl model."""

import argparse
import gzip
import json
from math import gcd
from pathlib import Path

from itertools import combinations, product


def constraints():
    rays = [
        (0,) * (3 - length) + (1,) + tuple(reversed(tail))
        for length in (3, 2, 1, 0)
        for tail in product(range(3), repeat=length)
    ]
    index = {ray: i for i, ray in enumerate(rays)}

    def pairing(u, v):
        return (u[0] * v[2] + u[1] * v[3] - v[0] * u[2] - v[1] * u[3]) % 3

    planes = set()
    for i, j in combinations(range(40), 2):
        if pairing(rays[i], rays[j]) != 0:
            continue
        line = [i, j]
        for sign in (1, -1):
            v = tuple((a + sign * b) % 3 for a, b in zip(rays[i], rays[j]))
            first = next(a for a in v if a)
            line.append(index[tuple(first * a % 3 for a in v)])
        planes.add(tuple(sorted(line)))
    planes = sorted(planes)
    if len(planes) != 40 or any(len(set(line)) != 4 for line in planes):
        raise ValueError("Invalid commuting-plane geometry")
    equations = [
        [int(pairing(u, v) == 0) - 3 * int(i == j) for j, v in enumerate(rays)]
        for i, u in enumerate(rays)
    ]
    negatives = [[-x for x in row] for row in equations]
    upper = [[int(i == j) for j in range(40)] for i in range(40)]
    incidence = [[int(i in line) for i in range(40)] for line in planes]
    return equations + negatives + upper + incidence, planes


def right_sides(zeros, planes):
    return [12] * 40 + [-12] * 40 + [3] * 40 + [
        4 if sum(r in zeros for r in line) >= 2 else 7 for line in planes
    ]


def verify_dual(dual, matrix, rhs, zeros):
    if not dual or not all(0 <= i < len(rhs) and isinstance(c, int) and c > 0 for i, c in dual):
        return False
    return (
        sum(rhs[i] * c for i, c in dual) < 0
        and all(
            sum(matrix[i][j] * c for i, c in dual) >= 0
            for j in range(40) if j not in zeros
        )
    )


def proposed_dual(multipliers, matrix, rhs, zeros):
    for scale in (100, 10000, 1000000, 100000000):
        rounded = [max(0, round(scale * float(y))) for y in multipliers]
        # Repair tiny negative coefficients using the available bounds x_j <= 3.
        active = [(i, c) for i, c in enumerate(rounded) if c]
        for j in range(40):
            if j not in zeros:
                coefficient = sum(matrix[i][j] * c for i, c in active)
                rounded[80 + j] += max(0, -coefficient)
        common = gcd(*rounded)
        if common == 0:
            continue
        witness = [[i, c // common] for i, c in enumerate(rounded) if c]
        if verify_dual(witness, matrix, rhs, zeros):
            return witness
    raise RuntimeError(f"Could not verify negative phase-one optimum at zeros {sorted(zeros)}")


def encode(zeros):
    return f"{sum(1 << r for r in zeros):010x}"


def generate():
    import numpy as np
    from scipy.optimize import linprog

    exact_matrix, planes = constraints()
    matrix = np.array(exact_matrix)
    incidence = matrix[120:]
    phase_matrix = np.c_[matrix, -np.ones(matrix.shape[0])]
    objective = np.r_[np.zeros(40), 1]
    nodes = {}

    def search(zeros):
        key = encode(zeros)
        if key in nodes:
            return
        rhs = right_sides(zeros, planes)
        bounds = [(0, 0) if r in zeros else (0, None) for r in range(40)] + [(0, None)]
        sol = linprog(objective, A_ub=phase_matrix, b_ub=rhs, bounds=bounds, method="highs-ds")
        if not sol.success:
            raise RuntimeError(sol.message)
        if sol.fun > 1e-8:
            nodes[key] = {"dual": proposed_dual(-sol.ineqlin.marginals, exact_matrix, rhs, zeros)}
            return

        unhit = [i for i, line in enumerate(planes) if zeros.isdisjoint(line)]
        if not unhit:
            raise RuntimeError(f"Feasible complete branch at prescribed zeros {sorted(zeros)}")
        # Try the plane whose zero requirement is most violated at the LP solution.
        i = max(unhit, key=lambda j: (min(sol.x[r] for r in planes[j]), incidence[j] @ sol.x[:40]))
        for r in planes[i]:
            search(zeros | {r})
        nodes[key] = {"plane": i}

    search(frozenset({0, 1}))
    return nodes


def verify(nodes):
    matrix, planes = constraints()
    visited = set()

    def search(zeros):
        key = encode(zeros)
        if key in visited:
            return
        node = nodes[key]
        if set(node) == {"dual"}:
            if not verify_dual(node["dual"], matrix, right_sides(zeros, planes), zeros):
                raise ValueError(f"Invalid dual at {key}")
        elif set(node) == {"plane"}:
            i = node["plane"]
            if not isinstance(i, int) or not 0 <= i < len(planes) or not zeros.isdisjoint(planes[i]):
                raise ValueError(f"Invalid branching plane at {key}")
            for r in planes[i]:
                search(zeros | {r})
        else:
            raise ValueError(f"Invalid node at {key}")
        visited.add(key)

    search(frozenset({0, 1}))
    if visited != set(nodes):
        raise ValueError("Certificate contains unvisited nodes")
    return {"nodes": len(visited), "dual_leaves": sum("dual" in nodes[key] for key in visited)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.verify:
        with gzip.open(args.certificate, "rt", encoding="utf-8") as stream:
            nodes = json.load(stream)
    else:
        nodes = generate()
    status = verify(nodes)
    if not args.verify:
        payload = json.dumps(nodes, separators=(",", ":"), sort_keys=True).encode()
        args.certificate.write_bytes(gzip.compress(payload, mtime=0))
    print(json.dumps(status))


if __name__ == "__main__":
    main()
