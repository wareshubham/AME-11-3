"""Certify affine cuts using antisymmetrizer rows and normalized closures."""
import argparse
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]


def load_module(name, path):
    spec = spec_from_file_location(name, EXP / path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def normalize(row):
    ordered = sorted(row.items())
    return tuple((k, c / abs(ordered[0][1])) for k, c in ordered)


def choose_cut(row, keep, reflection, closed):
    omitted = {k: c for k, c in row.items() if k not in keep}
    if not omitted or not omitted.keys() <= reflection:
        return None
    signs = {c > 0 for c in omitted.values()}
    if len(signs) != 1 or not omitted.keys() & closed.keys():
        return None
    sign = 1 if True in signs else -1
    known = {k: sign * c for k, c in row.items() if k in keep and k}
    if not known:
        return None
    scale = abs(known[min(known)])
    constant = sign * row.get((), 0)
    constant += sum(sign * c * closed.get(k, 0) for k, c in omitted.items())
    return normalize(known), constant / scale, sign


def verify_cut(cert, keep, raw, projection):
    row = projection.independent_row(cert["background"], cert["tail"])
    omitted = set(row) - keep
    reflection = {}
    closed = {}
    evidence = []
    for key in sorted(omitted):
        cut = raw.find_cut(key)
        assert cut is not None and cut
        reflection[key] = cut
        source = [(e, n) for z, e, n in raw.closure_terms(key, cut) if not z]
        if source:
            splice, pairs = min(source, key=lambda pair: 2 * pair[0] + pair[1])
            bound = Fraction(3)**(-2 * splice - pairs)
            evidence.append(dict(key=key, cut=cut, splice=splice, identity_pairs=pairs,
                                 lower=str(bound)))
            closed[key] = bound
        else:
            evidence.append(dict(key=key, cut=cut, lower="0"))
    form, constant, sign = choose_cut(row, keep, reflection.keys(), closed)
    assert (form, constant, sign) == (cert["form"], cert["constant"], cert["sign"])
    return evidence


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mirrors")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    raw = load_module("raw_reflection", "six-copy-reflection/verify.py")
    projection = load_module("raw_projection", "free-erasure-lift-audit/check.py")
    sampled = load_module("sampled_reflection", "six-copy-reflection/check_reflection.py")
    saved = json.loads((EXP / "joint-fourier-fixed-support-positivity/result.json").read_text())
    point = {(): Fraction(1), **{(k, tuple(w)): Fraction(x) for (k, w), x in saved["assignment"]}}
    archived = json.loads((EXP / "joint-supported-full-positivity/obstruction.json").read_text())
    prior_row = archived["example"]["terms"]
    prior_form = {(k, tuple(w)): Fraction(t["coefficient"]) for t in prior_row
                  if t["key"] and "pin" in t["source"] for k, w in [t["key"]]}
    prior_scale = abs(prior_form[min(prior_form)])
    prior_constant = sum(Fraction(t["coefficient"]) * Fraction(t["bound"])
                         for t in prior_row if not t["key"] or "pin" not in t["source"])
    prior_cut = normalize(prior_form), prior_constant / prior_scale

    rows = [(i, bg, b, row) for i, (bg, b) in enumerate(islice(sampled.backgrounds(113006), 30000))
            if (row := sampled.relation(bg, b))]
    keys = sorted({k for _, _, _, row in rows for k in row if k})
    reflection = sampled.mirrors(args.mirrors, keys)
    assert len(reflection) == 284 and len(rows) == 5940 and len(point) == 897
    closed = {}
    for key, cut in reflection.items():
        bounds = [Fraction(3)**(-2 * e - n)
                  for z, e, n in sampled.closures(key, cut) if not z]
        if bounds:
            closed[key] = max(bounds)
    strongest = {}
    seen = set()
    count = 0
    for index, background, tail, row in rows:
        candidate = choose_cut(row, point.keys(), reflection.keys(), closed)
        if candidate is None:
            continue
        form, constant, sign = candidate
        count += 1
        seen.add((form, constant))
        if form not in strongest or constant > strongest[form]["constant"]:
            strongest[form] = dict(form=form, constant=constant, sign=sign,
                                   sample_index_zero_based=index, background=background, tail=tail)
    assert prior_cut in seen
    entries = []
    for form, cert in sorted(strongest.items()):
        evidence = verify_cut(cert, point.keys(), raw, projection)
        residual = cert["constant"] + sum(c * point[k] for k, c in form)
        entries.append(dict(cert, form=[[k, str(c)] for k, c in form],
                            constant=str(cert["constant"]), closure_evidence=evidence,
                            archived_cut=(form, cert["constant"]) == prior_cut,
                            pinned_residual=str(residual)))
    report = dict(seed=113006, sampled_occurrences=30000, nonzero_rows=len(rows),
                  reflection_keys=len(reflection), positive_constant_closures=len(closed),
                  eligible_occurrences=count, distinct_cuts=len(seen), retained_forms=len(entries),
                  additional_retained=sum(not r["archived_cut"] for r in entries),
                  excluded_at_archived_point=sum(Fraction(r["pinned_residual"]) > 0 for r in entries),
                  cuts=entries)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print({k: v for k, v in report.items() if k != "cuts"}, flush=True)


if __name__ == "__main__":
    main()
