"""Run the exact low-bit screen on the 119 unclassified ternary orbits."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryFile

from logical_sixth_root import COEFFICIENTS, graph_rays, instances


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modular_certificate", type=Path)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--complement-chunks", action="store_true",
                        help="Swap the two halves for an independent traversal order.")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()

    archived = json.loads(args.modular_certificate.read_text())
    residual = {r["representative"]: r["orbit_size"] for r in archived["records"] if r["graphs"]["2"] is None}
    if len(residual) != 119 or sum(residual.values()) != 4974066:
        raise ValueError("Unexpected modulo-two residual family")
    graphs = graph_rays()
    counts = Counter()
    seen = set()
    with TemporaryFile(mode="w+t") as encoded, args.output.open("w") as output:
        for representative, size in residual.items():
            _, equations, clauses = instances(representative, graphs)
            used = sorted({ray for clause in clauses for ray in clause})
            indices = {ray: i for i, ray in enumerate(used)}
            print(representative, size, len(used), len(clauses), file=encoded)
            for ray in used:
                masks = [value & COEFFICIENTS for value in equations[ray]]
                if args.complement_chunks:
                    masks = [(value >> 13) | ((value & 8191) << 13) for value in masks]
                print(*masks, file=encoded)
            for clause in clauses:
                print(len(clause), *(indices[r] for r in clause), file=encoded)
        encoded.seek(0)
        with subprocess.Popen([str(args.binary.resolve())], stdin=encoded, stdout=subprocess.PIPE, text=True) as process:
            for line in process.stdout:
                result = json.loads(line)
                representative, size = result["representative"], result["orbit_size"]
                if representative in seen or residual.get(representative) != size:
                    raise ValueError("Unexpected dyadic result record")
                seen.add(representative)
                count = result["first_order_candidates"]
                counts["first_order_candidates"] += count
                if count == 1:
                    counts["dyadic_excluded_orbits"] += 1
                    counts["dyadic_excluded_classes"] += size
                if count == 1 << len(result["span_basis"]):
                    counts["linear_candidate_sets"] += 1
                print(line.rstrip(), file=output, flush=True)
        if process.returncode or seen != residual.keys():
            raise ValueError("The dyadic search did not cover all residual inputs")
        summary = {"status": "complete", "residual_orbits": len(seen),
                   "dyadic_excluded_orbits": counts["dyadic_excluded_orbits"],
                   "dyadic_excluded_classes": counts["dyadic_excluded_classes"],
                   "linear_candidate_sets": counts["linear_candidate_sets"],
                   "first_order_candidates": counts["first_order_candidates"],
                   "source_sha256": sha256(args.modular_certificate.read_bytes()).hexdigest()}
        print(json.dumps(summary, sort_keys=True), file=output)
        print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
