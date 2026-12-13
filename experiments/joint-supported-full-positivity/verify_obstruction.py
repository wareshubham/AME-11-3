"""Replay the fixed-point obstruction without any optimizer."""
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


def replay(width_exe):
    swaps = load_module("raw_swaps", "three-copy-boundary-swaps/replay.py")
    projection = load_module("raw_projection", "free-erasure-lift-audit/check.py")
    archived = EXP / "joint-fourier-fixed-support-positivity/result.json"
    pinned = {(): Fraction(1)}
    pinned.update({(k, tuple(w)): Fraction(v)
                   for (k, w), v in json.loads(archived.read_text())["assignment"]})
    assert len(pinned) == 897
    rows, base, _, splits = swaps.load_six()
    grams = [(z, a, b, e + f) for z, (a, e), (b, f) in splits]
    signs = {key for _, a, b, _ in grams for key in (a, b)}
    closures = {}
    for key in base:
        cut = swaps.ref.find_cut(key)
        if cut:
            signs.add(key)
            for z, splice, identities in swaps.ref.closure_terms(key, cut):
                exponent = -2 * splice - identities
                grams.append((z, (), key, exponent))
                closures[key, z, exponent] = dict(cut=cut, splice=splice,
                                                   identity_pairs=identities)
    assert len(grams) == 18960 + 445
    keys = sorted((set(base) | set(pinned) | signs) - {()})
    powers = projection.read_widths(width_exe, keys)
    radius = {key: projection.rational_radius(e) for key, e in powers.items()}
    left = {key: Fraction(0) if key in signs else -r for key, r in radius.items()}
    right = radius | pinned
    left.update(pinned)
    initial = left.copy()
    sources = {}
    for center, first, second, exponent in grams:
        value = pinned.get(center, 0)
        if not value:
            continue
        required = Fraction(3)**exponent * value**2
        for key, partner in ((first, second), (second, first)):
            assert right[partner] > 0
            candidate = required / right[partner]
            if candidate > left[key]:
                left[key] = candidate
                sources[key] = (center, partner, exponent)
    assert all(lo <= right[key] for key, lo in left.items())
    failures = []
    for index, row in enumerate(rows):
        lo = sum(c * (left[key] if c > 0 else right[key]) for key, c in row.items())
        hi = sum(c * (right[key] if c > 0 else left[key]) for key, c in row.items())
        if not lo <= 0 <= hi:
            failures.append((len(row), index, lo, hi))
    term_count, index, lo, hi = min(failures)
    assert term_count == len(rows[index])
    nonempty = -1
    for number, (background, tail) in enumerate(islice(swaps.prior.backgrounds(113006), 30000)):
        if not swaps.prior.relation(background, tail):
            continue
        nonempty += 1
        if nonempty == index:
            break
    row = projection.independent_row(background, tail)
    assert row == rows[index]
    # To prove the contradiction only the endpoint closest to zero is needed.
    direction = 1 if lo > 0 else -1
    terms = []
    used_widths = set()
    for key, c in sorted(row.items()):
        coefficient = direction * c
        if key in pinned:
            bound, source = pinned[key], {"pin": str(pinned[key])}
        elif coefficient > 0 and key in sources:
            center, partner, exponent = sources[key]
            bound = left[key]
            source = dict(center=center, pinned_center=str(pinned[center]), partner=partner,
                          partner_upper=str(right[partner]), exponent=exponent)
            if partner == () and (key, center, exponent) in closures:
                source["reflection"] = closures[key, center, exponent]
            if partner not in pinned:
                used_widths.add(partner)
        elif coefficient > 0 and key in signs:
            bound, source = Fraction(0), {"nonnegative": True}
        else:
            bound = left[key] if coefficient > 0 else right[key]
            source = dict(width_exponent=powers[key])
            used_widths.add(key)
        terms.append(dict(key=key, coefficient=str(coefficient), bound=str(bound), source=source))
    widths = []
    for key in sorted(used_widths):
        e = projection.independent_width(key)
        assert powers[key] == e
        widths.append([key, e])
    gap = sum(Fraction(t["coefficient"]) * Fraction(t["bound"]) for t in terms)
    assert gap == (lo if direction == 1 else -hi) > 0
    return dict(tightened_diagonals=sum(left[key] > lo for key, lo in initial.items()),
                excluded_row_occurrences=len(failures), example=dict(
                    sample_index_zero_based=number, background=background, tail=tail,
                    multiplier=direction, lower_bound=str(gap), terms=terms, widths=widths))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("widths")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    proof = replay(args.widths)
    args.output.write_text(json.dumps(proof, indent=2) + "\n")
    print({k: v for k, v in proof.items() if k != "example"}, flush=True)
    print("Exact positive lower bound", proof["example"]["lower_bound"], flush=True)
