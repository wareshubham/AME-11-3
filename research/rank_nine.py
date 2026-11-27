"""Enumerate logical Pauli cosets of a codimension-two graph subcode."""
import json
from pathlib import Path
import numpy as np


def main():
    for line in Path("results/experiments.jsonl").read_text().splitlines():
        output = json.loads(line).get("stdout", "")
        if '"five_site_failures"' in output:
            graph = np.array(json.loads(output)["graph"])
            break
    else:
        raise ValueError("missing coupled-triple graph")

    x = np.indices((3,)*11, dtype=np.int16).reshape(11, -1).T
    z = x @ graph % 3
    weights = np.count_nonzero(x | z, axis=1)
    low = x[(weights > 0) & (weights <= 5)]
    rng = np.random.default_rng(91)
    for _ in range(20000):
        parity = rng.integers(0, 3, (2, 11))
        if np.any(np.all(low @ parity.T % 3 == 0, axis=1)):
            continue
        syndrome = x @ parity.T % 3
        labels = syndrome @ np.array([3, 1])
        if len(np.unique(labels)) == 9:
            break
    else:
        raise RuntimeError("no qualifying kernel in budget")

    minima = []
    for a, b in np.ndindex(3, 3):
        shifted = (z + a*parity[0] + b*parity[1]) % 3
        weight = np.count_nonzero(x | shifted, axis=1)
        if a == b == 0:
            weight[0] = 12  # omit identity when computing stabilizer minimum
        row = np.full(9, 12)
        np.minimum.at(row, labels, weight)
        minima.append(row.tolist())
    print(json.dumps(dict(parity=parity.tolist(), minima=minima)))


if __name__ == "__main__":
    main()
