"""Verify column independence of each augmented dephasing system modulo 101."""
import json
from itertools import product
from pathlib import Path

import numpy as np


def main():
    directions = np.array([v for v in product(range(3), repeat=6)
                           if any(v) and next(x for x in v if x) == 1])
    events = map(json.loads, Path("results/experiments.jsonl").read_text().splitlines())
    output = next(e["stdout"] for e in events if '"coordinate"' in e.get("stdout", "")
                  and '"directions"' in e["stdout"])
    for record in map(json.loads, output.splitlines()):
        u = np.array(record["directions"])
        commutes = (directions[:, :3] @ u[:, 3:].T - directions[:, 3:] @ u[:, :3].T) % 3 == 0
        same = (directions[:, None, :] == u).all(axis=2)
        matrix = np.column_stack((commutes.astype(int) - 9*same, np.full(len(directions), 4))) % 101
        for j in range(matrix.shape[1]):
            pivots = np.flatnonzero(matrix[j:, j])
            if not len(pivots):
                raise ArithmeticError("augmented columns dependent")
            k = j + pivots[0]
            matrix[[j, k]] = matrix[[k, j]]
            pivot = matrix[j] * pow(int(matrix[j, j]), -1, 101) % 101
            matrix[j+1:] = (matrix[j+1:] - matrix[j+1:, j, None]*pivot) % 101
        print(record["coordinate"], matrix.shape[1])


if __name__ == "__main__":
    main()
