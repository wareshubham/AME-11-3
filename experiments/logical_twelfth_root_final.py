"""Prepare all exact logical Weyl rays of the last twelfth-root sign case."""

import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryFile

from logical_prime_power_phases import DIRECTIONS, graph_rays, phase_masks


def run(archive, binary, output):
    with gzip.open(archive, "rt") as stream:
        pending = sorted((r["representative"], r["low_mask"]) for r in map(json.loads, stream)
                         if r.get("status") == "bounded_inconclusive")
    if pending != [(112, 64444254), (224, 64444254)]:
        raise ValueError("Unexpected twelfth-root residual")
    representative, mask = pending[0]
    with TemporaryFile(mode="w+t") as encoded:
        print(representative, mask, file=encoded)
        print(*DIRECTIONS, file=encoded)
        for row in phase_masks(representative):
            phase = [next(i for i, positions in enumerate(row) if positions & (1 << x)) for x in range(27)]
            print(*phase, file=encoded)
        for graph in graph_rays():
            print(*graph, file=encoded)
        encoded.seek(0)
        process = subprocess.run([str(binary.resolve())], stdin=encoded, capture_output=True, text=True, check=True)
    report = json.loads(process.stdout)
    report["status"] = "exact_blocker" if any(r["blocker_visits"] for r in report["rays"]) else "excluded"
    report["prior_certificate_sha256"] = sha256(archive.read_bytes()).hexdigest()
    data = json.dumps(report, sort_keys=True) + "\n"
    output.write_text(data)
    print(data, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    run(args.archive, args.binary, args.output)
