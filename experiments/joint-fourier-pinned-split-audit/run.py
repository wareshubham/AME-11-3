"""Audit every shared-center split on two nested fixed assignments."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("joint", EXP / "joint-four-cut-two-site/run.py")
joint = module_from_spec(spec)
spec.loader.exec_module(joint)
earlier, search, split = joint.earlier, joint.search, joint.split


def diagram_bound(diagram, pins, powers):
    key, exponent = diagram
    return (pins[key] if key in pins else earlier.projection.rational_radius(powers[key])) * Q(3)**(-exponent)


def replay_example(example, pins, powers):
    z, mask, left, right, kind, gap = example
    side = {i for i in range(2*z[0]) if mask >> i & 1}
    raw = earlier.verify.old.prior
    assert raw.double(z, side) == left
    assert raw.double(z, set(range(2*z[0])) - side) == right
    checks = []
    for diag in (left, right):
        key, exponent = diag
        if key not in pins:
            width = earlier.projection.independent_width(key)
            assert width == powers[key]
        else:
            width = None
        checks.append(dict(key=key, reduction_exponent=exponent, width_exponent=width,
                           pinned=key in pins, upper=str(diagram_bound(diag, pins, powers))))
    a, b = (Q(c["upper"]) for c in checks)
    assert gap == (min(a, b) if kind == "negative_diagonal" else a*b-pins[z]**2) < 0
    return dict(center=z, vertices=sorted(side), center_value=str(pins[z]),
                diagonals=checks, kind=kind, residual=str(gap))


def audit(occurrences, pins, powers):
    counts = Counter(tests=0, fully_specified=0, sign_failures=0,
                     determinant_failures=0, complete_failures=0, bounded_failures=0)
    best = {}
    for z, mask, left, right in occurrences:
        complete = left[0] in pins and right[0] in pins
        counts["tests"] += 1
        counts["fully_specified"] += complete
        a, b = (diagram_bound(diag, pins, powers) for diag in (left, right))
        if min(a, b) < 0:
            kind, gap = "negative_diagonal", min(a, b)
            counts["sign_failures"] += 1
        else:
            kind, gap = "negative_determinant_upper_bound", a*b-pins[z]**2
            if gap >= 0:
                continue
            counts["determinant_failures"] += 1
        counts["complete_failures" if complete else "bounded_failures"] += 1
        label = "fully_specified" if complete else "width_bounded"
        rank = (kind == "negative_diagonal", gap)
        if label not in best or rank < best[label][0]:
            best[label] = (rank, (z, mask, left, right, kind, gap))
    report = dict(counts=counts, independent_examples={
        label: replay_example(entry, pins, powers) for label, (_, entry) in best.items()
    })
    return report


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("output", type=Path)
    args = p.parse_args()
    path = EXP / "joint-reflection-cuts-feasibility/result.json"
    shared = {(): Q(1), **{(k, tuple(w)): Q(x) for (k, w), x in
                         json.loads(path.read_text())["assignment"]}}
    _, base, _, closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP / "six-copy-order-bounds/assignment.json.gz", base)
    prior = split.ref.load_assignment(EXP / "six-copy-reflection/assignment.json.gz", base)
    sampled, _, _ = split.collect(base, original, prior)
    _, signs = split.full_model(sampled, closures)
    centers = {k: list(islice((z for z in base if z[0] == k and original.get(z, 0)), 20))
               for k in (3, 4)}
    cases = list(search.raw_cases(centers))
    keys, _ = joint.two.keys_and_forms(cases, earlier.keys_for(base, shared, signs, cases))
    assert len(shared) == 897 and len(keys) == 65099
    sparse = earlier.read_values(EXP / "joint-four-cut-two-site/assignment.json.gz", keys)
    full = {k: sparse.get(k, Q(0)) for k in [(), *keys]}
    assert all(full[k] == v for k, v in shared.items())

    occurrences = [(z, mask, left, right) for z in sorted(set(shared)-{()})
                   for mask, left, right in split.splits(z)]
    terminals = {k for _, _, l, r in occurrences for k, _ in (l, r) if k}
    missing = terminals - shared.keys()
    powers = earlier.projection.read_widths(args.widths, sorted(missing))
    report = dict(seed=113006, centers=len(shared)-1, distinct_diagonals=len(terminals),
                  new_diagonals=len(terminals-full.keys()),
                  shared_only=audit(occurrences, shared, powers),
                  full_assignment=audit(occurrences, full, powers))
    args.output.write_text(json.dumps(report, indent=2)+"\n")
    print(report, flush=True)


if __name__ == "__main__":
    main()
