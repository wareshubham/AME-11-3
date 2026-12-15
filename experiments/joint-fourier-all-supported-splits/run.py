"""Fit the joint shared moments through the expanded supported split family."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]


def load(name, path):
    spec = spec_from_file_location(name, EXP / path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def decode(form):
    return {(k, tuple(word)): Q(c) for (k, word), c in form}


def split_model(keys, split):
    edges = {}
    diagonals = set()
    counts = Counter(tests=0, supported=0, available_diagonal_occurrences=0)
    for z in sorted(keys-{()}):
        for _, (a, e), (b, f) in split.splits(z):
            counts["tests"] += 1
            counts["available_diagonal_occurrences"] += (a in keys)+(b in keys)
            diagonals.update(k for k in (a,b) if k in keys and k)
            if a in keys and b in keys:
                counts["supported"] += 1
                edge = (z, *sorted((a,b)))
                edges[edge] = max(e+f, edges.get(edge, e+f))
    return edges, diagonals, dict(counts)


def blocks_for(edges, diagonals):
    blocks = [(("split_sign", k), 1, [{k:Q(1)}]) for k in sorted(diagonals)]
    for (z, a, b), h in sorted(edges.items()):
        if a == b and h % 2 == 0:
            if a == z:
                assert h == 0
                continue
            for sign in (1, -1):
                blocks.append((("equal_split", z, a, sign), 1,
                               [{a: Q(1), z: sign*Q(3)**(h//2)}]))
        else:
            blocks.append((("all_split", z, a, b), 2, [{a: Q(3)**(-h)}, {z:Q(1)}, {b:Q(1)}]))
    return blocks


def raw_replay(point, frozen):
    counts = Counter(tests=0, supported=0, available_diagonal_occurrences=0)
    for z in sorted(set(point)-{()}):
        for _, (a, e), (b, f) in frozen.raw_splits(z):
            counts["tests"] += 1
            for k in (a,b):
                if k in point:
                    assert point[k] >= 0
                    counts["available_diagonal_occurrences"] += 1
            if a in point and b in point:
                assert point[a]*point[b] >= Q(3)**(e+f)*point[z]**2
                counts["supported"] += 1
    return dict(counts)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mirrors")
    parser.add_argument("widths")
    parser.add_argument("report", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    support = load("supported", "joint-fourier-fixed-support-positivity/run.py")
    previous = load("four_cut", "joint-reflection-cuts-feasibility/run.py")
    closure = load("closure", "joint-normalized-closure-projection/run.py")
    free, affine = support.free, support.affine
    certs = json.loads((EXP / "joint-normalized-closure-projection/result.json").read_text())["cuts"]
    cuts = [{(): -Q(c["constant"]), **{k: -v for k, v in decode(c["form"]).items()}}
            for c in certs]
    assert len(cuts) == 4
    data = free.build(args.widths)
    rows, width, _, low, _ = affine.previous.projection(args.widths, data[3])
    eq = affine.exact_basis(rows)
    blocks, base, original, square_keys, count = support.model(args, rows, set(data[3]) | {()})
    details = data, rows, width, eq, low, blocks, base, original, square_keys, count

    edges, diagonals, counts = split_model(set(data[3]) | {()}, support.split)

    def replay(point):
        expanded = raw_replay(point, support.frozen)
        assert expanded == counts
        return dict(supported=support.replay(point, details), expanded_splits=expanded,
                    raw_cut_residuals=previous.independent_cuts(certs, point, support, closure))

    if args.verify:
        report = json.loads(args.report.read_text())
        assert replay({(): Q(1), **decode(report["assignment"])}) == report["replay"]
        print("Exact joint witness replayed with all supported shared-center splits", flush=True)
        return

    pack, substitutions = affine.reduce_model(data, eq, low + cuts)
    mapped = [(label, n, [affine.substitute(r, substitutions) for r in forms])
              for label, n, forms in blocks + blocks_for(edges, diagonals)]
    unique = {tuple(tuple(sorted(form.items())) for form in forms): (label, n, forms)
              for label, n, forms in mapped}
    pack[3].extend(support.canonical_blocks(unique.values()))
    report = dict(seed=113006, coordinates=len(data[3]), affine_equalities=len(eq),
                  projected_width_inequalities=len(low), reflection_cuts=len(cuts),
                  expanded_counts=counts, unique_split_edges=len(edges),
                  available_diagonal_keys=len(diagonals), attempts=[])
    free.save(args.report, report)
    solution, steps, _ = free.propose(*pack)
    report["numerical"] = dict(status=str(solution.status), margin=float(solution.x[-1]))
    free.save(args.report, report)
    for denominator in (10**9, 10**13, 10**16):
        point = {(): Q(1), **{k: steps[k] * Q(round(x * denominator), denominator)
                             for k, x in zip(pack[1], solution.x)}}
        for k, form in substitutions.items():
            point[k] = free.four.evaluate(form, point)
        model = free.four.fit.common
        fourier, _ = model.assess(model.entry_values(data[1], point, set(point)))
        direct = free.joint.spectral.assess
        failures = dict(fourier=fourier.get("excluded_masks", 0),
                        base=len(direct(data[0][4], point)["failures"]),
                        sampled=len(direct(blocks, point)["failures"]),
                        inequalities=sum(free.four.evaluate(r, point) < 0 for r in low + cuts),
                        expanded=sum(min(point[a], point[b]) < 0 or
                                     point[a]*point[b] < Q(3)**h*point[z]**2
                                     for (z,a,b),h in edges.items()),
                        expanded_signs=sum(point[k] < 0 for k in diagonals),
                        widths=sum(point[k]**2 * 3**data[4][k] > 1 for k in data[3]))
        report["attempts"].append(dict(denominator=denominator, failures=failures))
        free.save(args.report, report)
        if not any(failures.values()):
            report["replay"] = replay(point)
            report["assignment"] = [[k, str(point[k])] for k in data[3]]
            break
    free.save(args.report, report)
    print({k: v for k, v in report.items() if k != "assignment"}, flush=True)


if __name__ == "__main__":
    main()
