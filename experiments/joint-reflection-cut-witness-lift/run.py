"""Lift the four-cut point or certify an outward row obstruction."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("full_lift", EXP / "joint-supported-full-positivity/run.py")
full = module_from_spec(spec)
spec.loader.exec_module(full)
earlier, search, split = full.earlier, full.search, full.split


def obstruction(rows, cones, signs, pins, widths):
    projection = earlier.projection
    upper = {k: projection.rational_radius(e) for k, e in widths.items()} | pins
    lower = {k: (Q(0) if k in signs else -v) for k, v in upper.items()} | pins
    sources = {}
    for (z, a, b), h in cones.items():
        value = pins.get(z)
        if not value:
            continue
        for k, partner in ((a, b), (b, a)):
            assert upper[partner] > 0
            bound = Q(3)**h * value**2 / upper[partner]
            if bound > lower[k]:
                lower[k] = bound
                sources[k] = (z, partner, h)
    assert all(lo <= upper[k] for k, lo in lower.items())
    bad = []
    for i, row in enumerate(rows):
        for sign in (1, -1):
            gap = sum(sign*c*(lower[k] if sign*c > 0 else upper[k]) for k, c in row.items())
            if gap > 0:
                bad.append((len(row), i, sign, gap))
    report = dict(tightened_diagonals=len(sources), excluded_row_occurrences=len(bad))
    if not bad:
        return report

    _, selected, sign, gap = min(bad)
    raw = earlier.verify.old
    sampled = ((index, bg, tail, row)
               for index, (bg, tail) in enumerate(islice(raw.prior.backgrounds(113006), 30000))
               if (row := raw.prior.relation(bg, tail)))
    index, bg, tail, row = next(islice(sampled, selected, None))
    assert projection.independent_row(bg, tail) == row == rows[selected]
    _, base, _, splits = raw.load_six()
    positive = {k for _, (a, _), (b, _) in splits for k in (a, b)}
    raw_grams = {(z, *sorted((a, b)), e+f) for z, (a, e), (b, f) in splits}
    for key in base:
        cut = raw.ref.find_cut(key)
        if cut:
            positive.add(key)
            raw_grams.update((z, (), key, -2*e-n) for z, e, n in raw.ref.closure_terms(key, cut))

    def replay_upper(key):
        if key in pins:
            return pins[key], {"pin": str(pins[key])}
        exponent = projection.independent_width(key)
        assert exponent == widths[key]
        return projection.rational_radius(exponent), {"width_exponent": exponent}

    evidence = []
    for key, coefficient in sorted(row.items()):
        c = sign * coefficient
        if key in pins or c < 0:
            bound, source = replay_upper(key)
        elif key in sources:
            z, partner, h = sources[key]
            assert (z, *sorted((key, partner)), h) in raw_grams
            cap, cap_source = replay_upper(partner)
            bound = Q(3)**h * pins[z]**2 / cap
            source = dict(center=z, value=str(pins[z]), partner=partner,
                          partner_upper=str(cap), partner_source=cap_source, exponent=h)
        elif key in positive:
            bound, source = Q(0), {"nonnegative": True}
        else:
            cap, source = replay_upper(key)
            bound = -cap
        evidence.append(dict(key=key, coefficient=str(c), bound=str(bound), source=source))
    assert sum(Q(t["coefficient"])*Q(t["bound"]) for t in evidence) == gap > 0
    report["certificate"] = dict(sample_index_zero_based=index, background=bg, tail=tail,
                                 orientation=sign, gap=str(gap), terms=evidence)
    return report


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("report", type=Path)
    p.add_argument("witness", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    saved = json.loads((EXP / "joint-reflection-cuts-feasibility/result.json").read_text())
    pins = {(): Q(1), **{(k, tuple(w)): Q(x) for (k, w), x in saved["assignment"]}}
    rows, base, _, terms = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP / "six-copy-order-bounds/assignment.json.gz", base)
    prior = split.ref.load_assignment(EXP / "six-copy-reflection/assignment.json.gz", base)
    blocks, _, _ = split.collect(base, original, prior)
    cones, signs = split.full_model(blocks, terms)
    centers = {k: list(islice((z for z in base if z[0] == k and original.get(z, 0)), 20))
               for k in (3, 4)}
    cases = list(search.raw_cases(centers))
    order = earlier.keys_for(base, pins, signs, cases)
    widths = earlier.projection.read_widths(args.widths, order)
    assert not full.prev.old.fixed_failures(cones, signs, pins)
    assert not earlier.direct_swap([(k, nodes) for k, nodes in cases
                                    if all(z in pins for z, _ in nodes)], pins)
    audit = obstruction(rows, cones, signs, pins, widths)
    if args.verify:
        report = json.loads(args.report.read_text())
        assert json.loads(json.dumps(audit)) == report["outward_audit"]
        if "replay" in report:
            point = earlier.read_values(args.witness, order)
            assert full.independent(point, order, pins, args.widths, report["signed"]) == report["replay"]
        print("Exact certificate replayed", flush=True)
        return

    report = dict(seed=113006, pins=len(pins)-1, coordinates=len(order),
                  outward_audit=audit, attempts=[])
    def save():
        args.report.write_text(json.dumps(report, indent=2) + "\n")

    save()
    if "certificate" not in audit:
        old_order = sorted((set(base) | set(pins)) - {()})
        reference = earlier.read_values(EXP / "joint-fourier-affine-completion/assignment.json.gz", old_order)
        reference.update(pins)
        needed = {edge: h for edge, h in cones.items() if not set(edge) <= pins.keys()}
        unique = sorted({nodes for _, nodes in cases})
        exact = None
        for signed in (False, True):
            point, status = search.solve("secants", rows, needed, signs, order, widths,
                                         reference, set(pins)-{()}, {}, unique if signed else [],
                                         anchor=signed)
            report["attempts"].append(dict(signed=signed, **status))
            print(status, flush=True)
            save()
            if point is not None:
                assert split.audit(point, signs, cones) == (0, 0)
                exact = reference = point
                report["signed"] = signed
        if exact is not None:
            report["replay"] = full.independent(exact, order, pins, args.widths, report["signed"])
            search.lift.save(args.witness, order, exact)
    save()
    print({k: v for k, v in audit.items() if k != "certificate"}, flush=True)
    if "certificate" in audit:
        print("Exact row gap", audit["certificate"]["gap"], flush=True)


if __name__ == "__main__":
    main()
