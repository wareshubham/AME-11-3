"""Search full-amplitude tensors by averaging nearest flat-cut projections."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from time import monotonic

import numpy as np

from cross_cut_frames import DAHBI_GRAPH
from evaluator.numerical import evaluate
from unrestricted_stiefel import Cut


def correction(state, cut):
    tensor = state.reshape(cut.shape)
    flat = tensor.transpose(cut.axes).reshape(cut.rows, -1)
    values, vectors = np.linalg.eigh(flat @ flat.conj().T)
    if values[0] <= values[-1] * 1e-12:
        left, _, right = np.linalg.svd(flat, full_matrices=False)
        projected = (left @ right) / np.sqrt(cut.rows)
    else:
        factors = 1 / np.sqrt(cut.rows * values)
        projected = (vectors * factors) @ (vectors.conj().T @ flat)
    return (projected - flat).reshape(cut.shape).transpose(cut.inverse).ravel()


def control():
    rng = np.random.default_rng(42)
    state = rng.normal(size=27) + 1j * rng.normal(size=27)
    state /= np.linalg.norm(state)
    cut = Cut((1,), 3, 3)
    updated = state + correction(state, cut)
    if np.linalg.norm(cut.residual(updated)[1]) > 1e-12:
        raise ValueError("Polar projection failed the full-rank control")
    rank_one = np.zeros(27, dtype=np.complex128)
    rank_one[0] = 1
    if np.linalg.norm(cut.residual(rank_one + correction(rank_one, cut))[1]) > 1e-12:
        raise ValueError("Polar projection failed the rank-one control")


def graph_state():
    adjacency = np.array([list(row) for row in DAHBI_GRAPH], dtype=int)
    digits = np.indices((3,)*11).reshape(11, -1)
    exponent = np.sum(digits * (np.triu(adjacency, 1) @ digits), axis=0) % 3
    return np.exp(2j*np.pi*exponent/3) / np.sqrt(3**11)


def run(args):
    control()
    runs = []
    best = None
    cuts = {}
    starts = (("checkpoint", 0),) if args.initial else (("gaussian", 601), ("perturbed_graph", 602))
    for kind, seed in starts:
        rng = np.random.default_rng(seed)
        state = rng.normal(size=3**11) + 1j*rng.normal(size=3**11)
        state /= np.linalg.norm(state)
        if kind == "checkpoint":
            state = np.load(args.initial, allow_pickle=False).reshape(-1)
            state /= np.linalg.norm(state)
        if kind == "perturbed_graph":
            state = graph_state() + 0.02*state
            state /= np.linalg.norm(state)
        records = []
        runs.append({"start": kind, "seed": seed, "checkpoints": records})
        start = monotonic()
        accepted = None
        stats = None
        step = 1.0
        for iteration in range(args.updates + 1):
            candidate = evaluate(state)
            score = candidate["max_defect"], candidate["mean_defect"]
            improved = stats is None or score < (stats["max_defect"], stats["mean_defect"])
            if improved:
                stats, accepted = candidate, state.copy()
                step = min(1.0, step*1.25)
            else:
                step *= 0.5
            record = {"iteration": iteration, "accepted": improved,
                      "max_defect": score[0], "mean_defect": score[1],
                      "cuts": candidate["cut_count"]}
            records.append(record)
            print(json.dumps({"start": kind, **record}), flush=True)
            if best is None or score < best:
                best = score
                np.save(args.candidate, state, allow_pickle=False)
            args.output.write_text(json.dumps({
                "best_max_defect": best[0], "best_mean_defect": best[1],
                "candidate_sha256": sha256(args.candidate.read_bytes()).hexdigest(),
                "runs": runs,
            }, indent=2) + "\n")
            if iteration == args.updates or step < 1e-4 or monotonic()-start >= args.seconds_per_seed:
                break
            worst = sorted(stats["cuts"], key=lambda row: (-row["defect"], row["sites"]))[:12]
            keys = [tuple(row["sites"]) for row in worst]
            for key in keys:
                if key not in cuts:
                    cuts[key] = Cut(key, 11, 3)
            delta = sum(correction(accepted, cuts[key]) for key in keys) / len(keys)
            state = accepted + step*delta
            state /= np.linalg.norm(state)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output", type=Path, required=True)
    cli.add_argument("--candidate", type=Path, required=True)
    cli.add_argument("--seconds-per-seed", type=float, default=120)
    cli.add_argument("--updates", type=int, default=12)
    cli.add_argument("--initial", type=Path)
    run(cli.parse_args())
