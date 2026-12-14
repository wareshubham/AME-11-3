"""Join the preceding shared moment lift to the sampled two-site Grams."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]


def load(name, path):
    spec = spec_from_file_location(name, EXP / path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


full = load("full", "joint-supported-full-positivity/run.py")
two = load("two_site", "free-erasure-two-site-lift/run.py")
earlier, search, split = full.earlier, full.search, full.split


def raw_baseline(groups, cases, values, known):
    site_pairs = list(combinations(range(11), 2))
    centers = dict.fromkeys(nodes[0][0] for _, nodes in cases)
    labels = [(k, ab) for k in centers for ab in combinations(range(k[0]), 2)]
    counts = dict(complete=0, violations=0, complete_violations=0, missing_pair_occurrences=0)
    example = None
    for (nodes, diagonal), (key, ab) in zip(groups, labels, strict=True):
        assert nodes[0][0] == key
        assert all(k in known for k, _ in [*nodes[:12], diagonal])
        g, *singles = [search.value(values, node) for node in nodes[:12]]
        gap = search.value(values, diagonal) - g*g
        gap -= Q(9, 8) * sum((h-g/3)**2 for h in singles)
        observed = []
        for (i, j), node in zip(site_pairs, nodes[12:], strict=True):
            if node[0] in known:
                observed.append((i, j))
                gap -= Q(81,64) * (search.value(values, node)-(singles[i]+singles[j])/3+g/9)**2
        complete = len(observed) == 55
        counts["complete"] += complete
        counts["violations"] += gap < 0
        counts["complete_violations"] += complete and gap < 0
        counts["missing_pair_occurrences"] += 55-len(observed)
        if gap < 0 and (example is None or (complete and example["available_pairs"] < 55)):
            example = dict(center=key, ket_pair=ab, slack=str(gap), available_pairs=len(observed))
            control = load("raw_gram", "two-site-centered-boundary/audit.py")
            assert control.verify_example(example, observed, values)
    return dict(counts=counts, example=example)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("report", type=Path)
    p.add_argument("witness", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    points = json.loads((EXP / "joint-reflection-cuts-feasibility/result.json").read_text())
    pins = {(): Q(1), **{(k, tuple(w)): Q(x) for (k, w), x in points["assignment"]}}
    rows, base, _, closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP / "six-copy-order-bounds/assignment.json.gz", base)
    archived = split.ref.load_assignment(EXP / "six-copy-reflection/assignment.json.gz", base)
    sampled, _, _ = split.collect(base, original, archived)
    cones, signs = split.full_model(sampled, closures)
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z, 0)), 20))
               for k in (3, 4)}
    cases = list(search.raw_cases(centers))
    old_keys = earlier.keys_for(base, pins, signs, cases)
    keys, groups = two.keys_and_forms(cases, old_keys)
    raw_cases = list(earlier.verify.records(base, original))
    raw = two.independent.all_pairs(raw_cases)
    assert len(raw) == len(groups) == 180 and len(old_keys) == 65032
    assert set(keys) == set(old_keys) | {k for nodes, _ in raw for k, _ in nodes if k}
    widths = earlier.projection.read_widths(args.widths, keys)
    incumbent = earlier.read_values(EXP / "joint-reflection-cut-witness-lift/assignment.json.gz", old_keys)
    assert all(incumbent.get(k,0)==v for k,v in pins.items())
    baseline = raw_baseline(raw, raw_cases, incumbent, set(old_keys)|{()})

    def replay(values):
        result = full.independent(values, keys, pins, args.widths, True)
        minima = two.independent.exact_projections(raw, values)
        result.update(projection_grams=len(raw), minimum_projection_slacks=minima)
        return result

    if args.verify:
        report = json.loads(args.report.read_text())
        assert json.loads(json.dumps(baseline)) == report["baseline"]
        if "replay" in report:
            values = earlier.read_values(args.witness, keys)
            assert json.loads(json.dumps(replay(values))) == report["replay"]
        print("Exact two-site certificate replayed", flush=True)
        return

    buffer = Q(1, 50)
    cuts = []
    two.joint.propose(incumbent, groups, cuts, buffer)
    report = dict(seed=113006, coordinates=len(keys), pins=len(pins)-1,
                  buffer=str(buffer), baseline=baseline, initial_cuts=len(cuts), attempts=[])

    def save():
        args.report.write_text(json.dumps(report, indent=2)+"\n")

    save()
    print(baseline, flush=True)
    fit = {edge:h for edge,h in cones.items() if not set(edge) <= pins.keys()}
    unique = sorted({nodes for _, nodes in cases})
    anchor = {k for _, entries in groups for form, _ in entries for k, _ in form if k}
    for _ in range(6):
        point, status = search.solve("secants", rows, fit, signs, keys, widths, incumbent,
                                      set(pins)-{()}, {}, unique, cuts, True, anchor)
        report["attempts"].append(status)
        if point is None:
            save()
            print(status, flush=True)
            break
        before = len(cuts)
        failed, worst = two.joint.propose(point, groups, cuts, buffer)
        status.update(failed_projections=failed, worst_slack=worst, added_cuts=len(cuts)-before)
        save()
        print(status, flush=True)
        incumbent = point
        if not failed:
            assert split.audit(point, signs, cones) == (0, 0)
            report["replay"] = replay(point)
            search.lift.save(args.witness, keys, point)
            save()
            break


if __name__ == "__main__":
    main()
