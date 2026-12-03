"""Numerical joint search for a pure erasure code with flat five-site marginals."""

import argparse
from itertools import combinations
import json
from pathlib import Path
from time import monotonic

import numpy as np

from evaluator.numerical import evaluate
from experiments.gate_repair_fit import global_state
from experiments.unrestricted_stiefel import Cut, retract, tangent


def graph_state(graph):
    dimension = len(graph)
    digits = np.indices((3,) * dimension, dtype=np.int16).reshape(dimension, -1).T
    exponent = 2 * np.sum(digits * (digits @ np.asarray(graph, dtype=np.int16)), axis=1) % 3
    return (np.exp(2j * np.pi / 3) ** exponent).reshape((3,) * dimension)


def diagnostics(state, reference):
    results = evaluate(state)
    erasure = [cut for cut in results["cuts"] if reference in cut["sites"]]
    physical = [cut for cut in results["cuts"] if reference not in cut["sites"]]
    if (len(erasure), len(physical)) != (210, 252):
        raise ValueError("Unexpected cut partition")
    summary = {"max_defect": results["max_defect"], "mean_defect": results["mean_defect"],
               "erasure_max": max(c["defect"] for c in erasure),
               "erasure_mean": sum(c["defect"] for c in erasure) / len(erasure),
               "physical_max": max(c["defect"] for c in physical),
               "physical_mean": sum(c["defect"] for c in physical) / len(physical),
               "cut_count": results["cut_count"]}
    return summary, erasure, physical


def search_axes(reference):
    axes = (reference, *(i for i in range(11) if i != reference))
    cuts = {}
    for physical in combinations(range(11), 5):
        remapped = tuple(axes.index(i) for i in physical)
        cuts[physical] = Cut(remapped, 11, 3)
    return axes, cuts


def retract_code(state, axes):
    return retract(state.transpose(axes).reshape(3, -1), 3)


def selected_group(group, batch, temperature):
    strongest = sorted(group, key=lambda cut: (-cut["defect"], tuple(cut["sites"])))[:batch]
    losses = np.array([cut["defect"] for cut in strongest])
    weights = np.exp((losses - losses.max()) / temperature)
    return [(tuple(cut["sites"]), weight / weights.sum()) for cut, weight in zip(strongest, weights)]


def fit(initial, reference, name, args, register):
    axes, cuts = search_axes(reference)
    inverse = np.argsort(axes)
    state = retract_code(initial, axes)
    started = monotonic()
    summary, erasures, physical = diagnostics(state.reshape((3,) * 11).transpose(inverse), reference)
    step = 0.16
    for epoch in range(args.epochs + 1):
        register(name, reference, epoch, state.reshape((3,) * 11).transpose(inverse), summary)
        if epoch == args.epochs or monotonic() - started >= args.seconds_per_seed:
            break
        # The erasure block receives extra weight early. Finish by minimizing
        # the same worst-five-cut objective as the unchanged evaluator.
        stage = epoch < args.erasure_epochs
        fraction = 0.72 if stage else (0.62 if summary["erasure_max"] > summary["physical_max"] else 0.38)
        temperature = max(0.005, 0.025 * (0.93**epoch))
        groups = ((fraction, selected_group(erasures, args.batch, temperature)),
                  (1 - fraction, selected_group(physical, args.batch, temperature)))
        old = state
        for _ in range(2):
            gradient = sum(group_weight * weight * cuts[cut].gradient(state)
                           for group_weight, group in groups for cut, weight in group)
            state = retract(state - step * tangent(state, gradient, 3), 3)
        new, new_e, new_p = diagnostics(state.reshape((3,) * 11).transpose(inverse), reference)

        def score(item):
            if stage:
                return (item["erasure_max"] + 0.25 * item["physical_max"],
                        item["max_defect"], item["mean_defect"])
            return item["max_defect"], item["mean_defect"]

        if score(new) < score(summary):
            summary, erasures, physical = new, new_e, new_p
            step = min(0.25, step * 1.10)
        else:
            state = old
            step = max(0.01, step * 0.55)


def controls():
    tensor = np.zeros((3,) * 4, dtype=complex)
    for a in range(3):
        for b in range(3):
            tensor[a, b, (a + b) % 3, (a + 2 * b) % 3] = 1 / 3
    assessment = evaluate(tensor, n=4, d=3)
    if assessment["max_defect"] > 1e-27 or assessment["cut_count"] != 6:
        raise ValueError("Four-qutrit AME encoding failed")
    code = tensor.reshape(3, -1)
    if not np.allclose(code @ code.conj().T, np.eye(3) / 3, atol=1e-14):
        raise ValueError("Logical encoding isometry control failed")
    for erased in range(1, 4):
        kept = tuple(site for site in range(4) if site not in (0, erased))
        block = tensor.transpose(kept + (0, erased)).reshape(9, 9) * np.sqrt(3)
        if not np.allclose(block.conj().T @ block, np.eye(9) / 3, atol=1e-14):
            raise ValueError("Erasure-block normalization failed")
    rng = np.random.default_rng(42)
    state = retract(rng.normal(size=(3, 27)) + 1j * rng.normal(size=(3, 27)), 3)
    cut = Cut((2, 0), 4, 3)
    direction = rng.normal(size=state.shape) + 1j * rng.normal(size=state.shape)
    direction /= np.linalg.norm(direction)
    def loss(value):
        return 9 * np.linalg.norm(cut.residual(value)[1])**2
    step = 1e-6
    numerical = (loss(state + step * direction) - loss(state - step * direction)) / (2 * step)
    if abs(numerical - np.vdot(cut.gradient(state), direction).real) > 1e-7:
        raise ValueError("Logical-axis gradient control failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--incumbent", type=Path)
    parser.add_argument("--restart-only", action="store_true")
    parser.add_argument("--reference", type=int, choices=range(11))
    parser.add_argument("--graph", type=Path)
    parser.add_argument("--gate", type=Path, default=Path("experiments/r06-gate-repair-fit.output.json"))
    parser.add_argument("--seconds-per-seed", type=float, default=77)
    parser.add_argument("--erasure-epochs", type=int, default=6)
    parser.add_argument("--epochs", type=int, default=26)
    parser.add_argument("--batch", type=int, default=10)
    args = parser.parse_args()
    controls()
    if args.control:
        print("Four-qutrit encoding, erasure flattenings and logical-axis gradient controls passed.")
        return
    if not all((args.output, args.candidate)) or min(args.epochs, args.batch) < 1:
        parser.error("Provide the output and candidate paths and positive epochs and batch size.")
    incumbent = np.load(args.incumbent, allow_pickle=False) if args.incumbent else None
    if args.restart_only:
        if incumbent is None:
            parser.error("--restart-only requires --incumbent.")
        starts = [("prior_unrestricted_incumbent", incumbent, args.reference)]
    else:
        if args.graph is None:
            parser.error("Provide --graph for the three-start experiment.")
        frozen_graph = json.loads(args.graph.read_text())
        gate = min(json.loads(args.gate.read_text())["candidate_reports"], key=lambda item: item["best"]["score"])
        unitary = np.array(gate["best"]["unitary_real"]) + 1j * np.array(gate["best"]["unitary_imag"])
        gate_seed = global_state(unitary, tuple(i - 1 for i in gate["support"]))
        starts = [("graph", graph_state(frozen_graph["adjacency"]), frozen_graph["reference_zero_based"]),
                  ("gate", gate_seed, None)]
        if incumbent is not None:
            starts.append(("prior_unrestricted_incumbent", incumbent, None))
        else:
            rng = np.random.default_rng(113)
            starts.append(("complex_gaussian", rng.normal(size=(3,) * 11) + 1j * rng.normal(size=(3,) * 11), 2))
    checkpoints = []
    best = None

    def register(name, reference, epoch, state, summary):
        nonlocal best
        entry = {"seed": name, "reference_zero_based": reference, "epoch": epoch, **summary}
        checkpoints.append(entry)
        score = (summary["max_defect"], summary["mean_defect"])
        if best is None or score < (best["max_defect"], best["mean_defect"]):
            best = entry
            np.save(args.candidate, state, allow_pickle=False)
        args.output.write_text(json.dumps({"checkpoints": checkpoints, "best": best}, indent=2) + "\n")

    for name, state, reference in starts:
        if reference is None:
            rows = evaluate(state)["cuts"]
            reference = min(range(11), key=lambda site: (
                sum(row["defect"] for row in rows if site in row["sites"]), site))
        fit(state, reference, name, args, register)
        print(json.dumps({"finished": name, "best": best}), flush=True)


if __name__ == "__main__":
    main()
