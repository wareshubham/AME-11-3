"""Replay the dyadic count with independent equations and reversed binary halves."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryFile

from verify_logical_sixth_root import MASK, VARIABLES, independent_geometry, phase_data, restrict


def reverse_halves(value):
    return (value >> 13) | ((value & 8191) << 13)


def encode_instances(out, residual):
    graphs = independent_geometry()
    for representative, size in residual.items():
        equations, _, clauses = phase_data(representative, graphs)
        used = sorted({r for clause in clauses for r in clause})
        indices = {r: i for i, r in enumerate(used)}
        print(representative, size, len(used), len(clauses), file=out)
        for ray in used:
            print(*(reverse_halves(eq & MASK) for eq in equations[ray]), file=out)
        for clause in clauses:
            print(len(clause), *(indices[ray] for ray in clause), file=out)
        yield representative, equations, clauses


def canonical_span(basis, reverse=False):
    values = [(reverse_halves(v >> 1) if reverse else v >> 1) for v in basis]
    if any(type(v) is not int or not 0 <= v < 2**27 or v % 2 for v in basis):
        raise ValueError("Invalid anchored span vector")
    answer = restrict((0,) * VARIABLES, values)
    if answer is None or sum(bool(v) for v in answer) != len(basis):
        raise ValueError("Dependent span basis")
    return answer


def all_clauses(mask, equations, clauses):
    bits = mask >> 1
    return all(any(all((bits & equation & MASK).bit_count() % 2 == 0 for equation in equations[ray])
                   for ray in clause) for clause in clauses)


def verify(source, certificate, binary):
    raw = source.read_bytes()
    residual = {r["representative"]: r["orbit_size"] for r in json.loads(raw)["records"] if r["graphs"]["2"] is None}
    *records, summary = map(json.loads, certificate.read_text().splitlines())
    if summary["source_sha256"] != sha256(raw).hexdigest() or len(records) != len(residual):
        raise ValueError("The modular source coverage does not match")
    with TemporaryFile(mode="w+t") as encoded:
        geometry = {i: (equations, clauses) for i, equations, clauses in encode_instances(encoded, residual)}
        encoded.seek(0)
        checked = subprocess.run([str(binary.resolve())], stdin=encoded, capture_output=True, text=True, check=True)
    rerun = list(map(json.loads, checked.stdout.splitlines()))
    seen = set()
    counts = Counter()
    for old, new in zip(records, rerun, strict=True):
        i, size = old["representative"], old["orbit_size"]
        if i in seen or residual.get(i) != size or (new["representative"], new["orbit_size"]) != (i, size):
            raise ValueError("Wrong residual orbit")
        seen.add(i)
        rank = len(old["span_basis"])
        if canonical_span(old["span_basis"]) != canonical_span(new["span_basis"], reverse=True):
            raise ValueError("The two sweeps disagree about the survivor span")
        count = old["first_order_candidates"]
        if not 1 <= count <= 1 << rank or count != new["first_order_candidates"]:
            raise ValueError("The two sweeps disagree about the number of survivors")
        equations, clauses = geometry[i]
        sample = old["sample"]
        other_sample = [reverse_halves(value >> 1) << 1 for value in new["sample"]]
        if (len(set(sample)) != min(count, 256) or not all(v % 2 == 0 and 0 <= v < 2**27 for v in sample)
                or sample[0] != 0 or not all(all_clauses(v, equations, clauses) for v in sample)):
            raise ValueError("A stored candidate failed its homogeneous clauses")
        if count <= 256 and set(sample) != set(other_sample):
            raise ValueError("The two complete small lists disagree")
        counts["first_order_candidates"] += count
        counts["dyadic_excluded_orbits"] += count == 1
        counts["dyadic_excluded_classes"] += size if count == 1 else 0
        counts["linear_candidate_sets"] += count == 1 << rank
        counts["weighted_nonzero_candidates"] += size * (count - 1)
    if seen != residual.keys() or any(summary[key] != counts[key] for key in (
            "first_order_candidates", "dyadic_excluded_orbits", "dyadic_excluded_classes", "linear_candidate_sets")):
        raise ValueError("Coverage or aggregate totals failed")
    return {"verified": True, "reversed_split": True, "independent_equations": True,
            "residual_orbits": len(seen), **dict(counts)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modular_certificate", type=Path)
    parser.add_argument("dyadic_certificate", type=Path)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.modular_certificate, args.dyadic_certificate, args.binary),sort_keys=True))
