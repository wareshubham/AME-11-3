"""Exact row and tensor-order bound checks. Run from the repository root."""
import argparse
import gzip
import json
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from itertools import islice, permutations
from pathlib import Path


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "handovers/six-copy-contractions"))
from search import backgrounds, four_qutrit_value, group, relation

sys.path.insert(0, str(HERE.parent / "six-copy-contractions-2026-12-08"))
from replay import solve


def edges(key):
    k, word = key
    counts = [[0]*k for _ in range(k)]
    for p in word:
        for a, b in enumerate(group(k)[0][p]):
            counts[a][b] += 1
    return tuple(tuple(row) for row in counts)


def order_bounds(executable, graphs):
    lines = []
    for graph in graphs:
        header = [len(graph), sum(graph[0])]
        lines.append(" ".join(map(str, header + [x for row in graph for x in row])))
    output = subprocess.run([executable], input="\n".join(lines)+"\n", text=True,
                            capture_output=True, check=True).stdout
    values = list(map(int, output.splitlines()))
    assert len(values) == len(graphs)
    return dict(zip(graphs, values))


def brute(graph):
    k = len(graph)
    n = sum(graph[0])
    best = 0
    for order in permutations(range(2*k)):
        seen = set()
        score = 0
        for v in order:
            if v < k:
                r = sum(graph[v][b] for b in range(k) if b+k in seen)
            else:
                r = sum(graph[a][v-k] for a in range(k) if a in seen)
            score += min(r, n-r)
            seen.add(v)
        best = max(best, score)
    return best


def controls(executable):
    words = [(2, (0,0,1,1)), (3, (0,1,2,4)), (3, (0,3,4,5)), (3, (1,2,2,5))]
    graphs = [edges(word) for word in words]
    bounds = order_bounds(executable, graphs)
    for word, graph in zip(words, graphs):
        exponent = bounds[graph]
        assert exponent == brute(graph)
        # The exact four-qutrit AME code tensor gives a second check.
        assert four_qutrit_value(*word)**2 * 3**exponent <= 1
    assert bounds[graphs[0]] == 4 and four_qutrit_value(*words[0]) == Fraction(1, 9)
    # On this two-copy balanced swap graph M=1/9, giving exponent 4 for d=3.


def residuals(rows, values):
    return sum(bool(sum(a*values.get(k, 0) for k, a in row.items())) for row in rows)


def ratios(values, exponents):
    return {key: values[key]**2 * 3**e for key, e in exponents.items() if values.get(key, 0)}


def repair(rows, free):
    # Translating by approximate rational free values changes the constants only.
    shifted = []
    for row in rows:
        row = row.copy()
        row[()] = row.get((), 0) + sum(a*free.get(k, 0) for k, a in row.items())
        shifted.append(row)
    correction, _ = solve(shifted)
    return {k: correction.get(k, 0)+free.get(k, 0) for k in correction.keys() | free.keys()}


def fit(rows, keys, exponents, basis, result):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, eye, hstack, vstack

    positions = {k:i for i,k in enumerate(keys)}
    # Multiply each variable by 3^floor(E/2). Its radius is now 1 or 1/sqrt(3).
    steps = {k: Fraction(1, 3**(exponents[k]//2)) for k in keys}
    ri, ci, data, rhs = [], [], [], []
    scales = []
    for i,row in enumerate(rows):
        scaled = {k:a*steps[k] for k,a in row.items() if k}
        target = -row.get((), 0)
        scale = max(abs(target), max(map(abs, scaled.values())))
        scales.append(scale)
        rhs.append(float(target/scale))
        for k,a in scaled.items():
            ri.append(i)
            ci.append(positions[k])
            data.append(float(a/scale))
    size = len(keys)
    A = coo_matrix((data,(ri,ci)),shape=(len(rows),size+1)).tocsr()
    radius = np.array([3**(-0.5*(exponents[k]%2)) for k in keys])
    # Minimize a shared factor z on all radii to leave room for rational recovery.
    pos = hstack([eye(size), -radius[:,None]])
    neg = hstack([-eye(size), -radius[:,None]])
    res = linprog(np.r_[np.zeros(size), 1], A_eq=A, b_eq=rhs, A_ub=vstack([pos,neg]),
                  b_ub=np.zeros(2*size), bounds=[(None,None)]*size+[(0,None)], method="highs",
                  options={"time_limit":60})
    result["lp_status"] = res.message
    if not res.success:
        return
    result["numeric_radius_factor"] = float(res.fun)
    if res.fun > 1:
        # A strict separation is checked against rational outward-rounded radii.
        y = [Fraction(float(a)).limit_denominator(10**10)/s for a,s in zip(res.eqlin.marginals,scales)]
        coeff = Counter()
        for row,mult in zip(rows,y):
            if mult:
                for k,a in row.items():
                    coeff[k] += a*mult
        c = abs(coeff.pop((),0))
        envelope = sum(abs(a)*steps[k]*(Fraction(577351,1000000) if exponents[k]%2 else 1)
                       for k,a in coeff.items())
        result["strict_dual_gap"] = str(c-envelope)
        if c > envelope:
            result["candidate_dual"] = [(i,str(a)) for i,a in enumerate(y) if a]
            return
    for denominator in (10**6, 10**10, 10**14):
        free = {k:steps[k]*Fraction(round(float(x)*denominator),denominator)
                for k,x in zip(keys,res.x) if k not in basis and x}
        solution = repair(rows, free)
        if all(v <= 1 for v in ratios(solution,exponents).values()):
            assert solution[()] == 1 and residuals(rows,solution) == 0
            result["verified_bounded_assignment"] = True
            result["nonzero_free_coordinates"] = sum(bool(x) for x in free.values())
            result["max_squared_ratio"] = str(max(ratios(solution,exponents).values()))
            return solution


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("orders")
    parser.add_argument("--witness", type=Path)
    args = parser.parse_args()
    exe = args.orders
    controls(exe)
    rows = [relation(bg, base) for bg,base in islice(backgrounds(113006),30000)]
    active = [r for r in rows if r]
    assert len(active) == 5940
    keys = sorted(set().union(*active) - {()})
    diagrams = {key:edges(key) for key in keys}
    graph_scores = order_bounds(exe, sorted(set(diagrams.values())))
    exponents = {k:graph_scores[g] for k,g in diagrams.items()}
    values, rank = solve(active)
    assert rank == 4357 and residuals(active,values) == 0
    scores = ratios(values,exponents)
    violations = {k:v for k,v in scores.items() if v > 1}
    result = dict(rows=len(rows), nonzero_rows=len(active), rank=rank, seed=113006,
                  coordinates=len(keys), distinct_graphs=len(graph_scores),
                  exponent_histogram=dict(sorted(Counter(exponents.values()).items())),
                  baseline_violations=len(violations), baseline_max_squared_ratio=str(max(scores.values())))
    if violations:
        k = max(violations, key=violations.get)
        result["baseline_counterexample"] = dict(key=k, value=str(values[k]), exponent=exponents[k])
        solution = fit(active, keys, exponents, values, result)
    else:
        solution = values
        result["verified_bounded_assignment"] = True
    if solution is not None and args.witness:
        entries = [[i, str(solution[k])] for i,k in enumerate(keys) if solution.get(k, 0)]
        witness = json.dumps(entries, separators=(",", ":")).encode()
        args.witness.write_bytes(gzip.compress(witness, mtime=0))
        result["nonzero_witness_coordinates"] = len(entries)
    print(json.dumps(result))


if __name__ == "__main__":
    main()
