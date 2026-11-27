"""Full marginal diagnostic for normalized pure states (not a proof)."""
from itertools import combinations
import numpy as np

def evaluate(state, n=11, d=3):
    a = np.asarray(state, dtype=np.complex128)
    if a.size != d**n or not np.isfinite(a).all():
        raise ValueError("Invalid dimension or nonfinite amplitudes")
    norm = np.linalg.norm(a)
    if not np.isfinite(norm) or norm == 0:
        raise ValueError("Invalid norm")
    a = (a / norm).reshape((d,)*n)
    k = n//2
    m = d**k
    target = np.eye(m)/m
    cuts = []
    for s in combinations(range(n), k):
        t = tuple(i for i in range(n) if i not in s)
        mat = a.transpose(s+t).reshape(m,-1)
        rho = mat @ mat.conj().T
        defect = float(m*np.linalg.norm(rho-target, 'fro')**2)
        cuts.append({"sites": list(s), "defect": defect})
    return {"max_defect": max(c["defect"] for c in cuts),
            "mean_defect": sum(c["defect"] for c in cuts)/len(cuts),
            "cut_count": len(cuts), "cuts": cuts,
            "input_norm": float(norm), "certified": False}
