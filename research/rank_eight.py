"""Check extensions of the recorded parity matrix by one coordinate."""
from itertools import product
import json
from pathlib import Path

import numpy as np


def main():
    records = [json.loads(line).get("stdout", "")
               for line in Path("results/experiments.jsonl").read_text().splitlines()]
    graph = np.array(json.loads(next(r for r in records if '"five_site_failures"' in r))["graph"])
    H = np.array(json.loads(next(r for r in records if '"minima"' in r and '"parity"' in r))["parity"])
    x = np.indices((3,)*11, dtype=np.int16).reshape(11, -1).T
    z = x @ graph % 3
    triples = np.array(list(product(range(3), repeat=3)))
    for i, coord in enumerate(np.eye(11, dtype=int)):
        parity = np.vstack((H, coord))
        labels = ((x @ parity.T) % 3) @ [9, 3, 1]
        if len(np.unique(labels)) != 27:
            raise ValueError("dependent parity check")
        surviving = []
        for t in triples:
            weights = np.count_nonzero(x | ((z + t @ parity) % 3), axis=1)
            weights[0] = 12 if not t.any() else weights[0]
            bad = set(labels[weights <= 5])
            for j, s in enumerate(triples):
                v = tuple(map(int, np.concatenate((t, s))))
                if any(v) and next(k for k in v if k) == 1 and j not in bad:
                    surviving.append(v)
        print(json.dumps(dict(coordinate=i, count=len(surviving), directions=surviving)))


if __name__ == "__main__":
    main()
