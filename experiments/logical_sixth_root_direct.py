"""Send unresolved residual orbits to the exact translation-line search."""

import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryFile

from logical_sixth_root import DIRECTIONS, graph_rays, instances


def prior_rows(path):
    raw = path.read_bytes()
    if path.suffix == ".gz":
        raw = gzip.decompress(raw)
    results = {}
    for line in raw.splitlines():
        item = json.loads(line)
        if "representative" in item:
            rep = item["representative"]
            if rep in results:
                raise ValueError("Repeated orbit in the first pass")
            results[rep] = item
    return results, sha256(raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modular_certificate", type=Path)
    parser.add_argument("first_pass", type=Path)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()

    records = json.loads(args.modular_certificate.read_text())["records"]
    residual = {r["representative"]: r["orbit_size"] for r in records if r["graphs"]["2"] is None}
    previous, digest = prior_rows(args.first_pass)
    if len(residual) != 119 or not set(previous) <= set(residual):
        raise ValueError("Unexpected residual phase orbits")
    unfinished = {i: size for i, size in residual.items()
                  if previous.get(i, {}).get("status") not in ("excluded", "blocking_example")}
    graphs = graph_rays()
    with TemporaryFile(mode="w+t") as encoded_data, args.output.open("w") as output:
        print(*DIRECTIONS, file=encoded_data)
        for representative, orbit_size in unfinished.items():
            masks, _, clauses = instances(representative, graphs)
            print(representative, orbit_size, len(clauses), file=encoded_data)
            for row in masks:
                print(*row, file=encoded_data)
            for clause in clauses:
                print(len(clause), *clause, file=encoded_data)
        encoded_data.seek(0)
        results = {}
        with subprocess.Popen([str(args.binary.resolve())], stdin=encoded_data, stdout=subprocess.PIPE,
                              text=True) as process:
            for line in process.stdout:
                record = json.loads(line)
                representative = record["representative"]
                if (representative in results or record["orbit_size"] != unfinished.get(representative)
                        or record["status"] not in ("excluded", "blocking_example")):
                    raise ValueError("Unexpected direct-search record")
                results[representative] = record
                print(line.rstrip(), file=output, flush=True)
                if record["status"] == "blocking_example":
                    print(line.rstrip(), flush=True)
        if process.returncode or results.keys() != unfinished.keys():
            raise ValueError("The direct search did not cover its full input")
        union = {**previous, **results}
        summary = {
            "status": "complete",
            "modular_certificate_sha256": sha256(args.modular_certificate.read_bytes()).hexdigest(),
            "first_pass_uncompressed_sha256": digest,
            "residual_orbits": len(union),
            "direct_orbits": len(results),
            "outcomes": dict(Counter(r["status"] for r in union.values())),
            "direct_sign_checks": sum(r["exact_sign_checks"] for r in results.values()),
            "direct_zero_derivatives": sum(r["zero_derivatives"] for r in results.values()),
        }
        print(json.dumps(summary, sort_keys=True), file=output)
        print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
