"""Recheck a numerical checkpoint and split the erasure residual by partial trace."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

import numpy as np

from evaluator.numerical import evaluate


def verify(candidate, record):
    state = np.asarray(np.load(candidate, allow_pickle=False), dtype=np.complex128).reshape((3,) * 11)
    best = record["best"]
    reference = best["reference_zero_based"]
    norm = np.linalg.norm(state.reshape(-1))
    code = np.sqrt(3) * np.moveaxis(state, reference, 0).reshape(3, -1).T
    error = np.linalg.norm(code.conj().T @ code - np.eye(3))
    if abs(norm - 1) > 1e-12 or error > 1e-12:
        raise ValueError("Stored amplitude tensor is not an isometric encoding")
    results = evaluate(state)
    erasure, physical, leakage, flatness, disagreement = [], [], [], [], []
    for cut in results["cuts"]:
        if reference not in cut["sites"]:
            physical.append(cut["defect"])
            continue
        erasure.append(cut["defect"])
        erased = tuple(i for i in cut["sites"] if i != reference)
        complement = tuple(i for i in range(11) if i not in cut["sites"])
        flat = (state / norm).transpose((reference, *erased, *complement)).reshape(243, 729)
        joint = flat @ flat.conj().T
        marginal = np.trace(joint.reshape(3, 81, 3, 81), axis1=0, axis2=2)
        leakage.append(float(243 * np.linalg.norm(joint - np.kron(np.eye(3) / 3, marginal))**2))
        flatness.append(float(81 * np.linalg.norm(marginal - np.eye(81) / 81)**2))
        disagreement.append(abs(erasure[-1] - leakage[-1] - flatness[-1]))
    if (len(erasure), len(physical), results["cut_count"]) != (210, 252, 462):
        raise ValueError("Incorrect erasure and physical cut counts")
    metrics = {"max_defect": results["max_defect"], "mean_defect": results["mean_defect"],
               "erasure_max": max(erasure), "physical_max": max(physical),
               "erasure_mean": sum(erasure) / len(erasure), "physical_mean": sum(physical) / len(physical)}
    if any(abs(best[k] - value) > 1e-12 for k, value in metrics.items()) or max(disagreement) > 1e-12:
        raise ValueError("Recomputed cut metrics differ")
    return {"sha256": sha256(candidate.read_bytes()).hexdigest(), "reference_zero_based": reference,
            "cut_count": results["cut_count"], "erasure_cuts": 210, "physical_cuts": 252,
            "isometry_frobenius_residual": float(error), **metrics,
            "erased_marginal_flatness_mean": sum(flatness) / len(flatness),
            "reference_leakage_mean": sum(leakage) / len(leakage),
            "decomposition_max_disagreement": max(disagreement), "certified": False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.candidate, json.loads(args.report.read_text())), indent=2))
