"""Attach the exact paired-swap variance equation to the full Gram model."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import gzip
import json
import os
import sys

import four_copy_full_gram_sdp as gram
from four_copy_conditioned_moments import conditioned_model
from four_copy_pair_moments import model, sectors

TARGET = Fraction(7 * 11 * comb(10, 5), 3 * 243**2)


def kernel(r):
    if r == 11:
        return 0
    return sum((-1)**j * comb(r, j) * comb(10-r, 5-j)
               for j in range(max(0, r-5), min(r, 5)+1))


def coefficient(count):
    n, (_, mp, pm, _) = count
    return kernel(mp+pm) * (5*n[0]+n[1]-n[4]+n[5]-n[8])


def augmented():
    counts, targets, columns, groups, partition = conditioned_model()
    def extended(selected):
        for i, col in zip(selected, columns(selected), strict=True):
            yield col + [(len(targets), coefficient(counts[i]))]
    return counts, targets + [TARGET], extended, groups, partition


def control():
    cycle = list(permutations(range(4))).index((2,3,1,0))
    assert [row[3][cycle] for row in sectors()] == [4,-4,0,0,4,-4,0,0,4]
    for r in range(11):
        direct = sum((-1)**sum(i < r for i in cut)
                     for cut in combinations(range(10), 5))
        assert direct == kernel(r)
    counts, _, _ = model()
    weights = gram.read_weights(Path("certificates/four_copy_full_gram_sdp.json.gz"))
    residual = sum(w*coefficient(counts[i]) for i,w in weights.items()) - TARGET
    digest = sha256(str(residual).encode()).hexdigest()
    assert digest == "e84e9dba449e91b6953f4e881f9e7acd9c058e0df020daa0cdf818082f046a7a"
    print("Exact archived residual verified:", digest, flush=True)


def retain_dual(path):
    import clarabel
    original = clarabel.DefaultSolver

    class RecordedSolver:
        def __init__(self, *args):
            self.solver = original(*args)

        def solve(self):
            result = self.solver.solve()
            with gzip.open(path, "wt") as output:
                json.dump({"status": str(result.status), "scaled_dual": list(result.z)}, output)
            return result

    clarabel.DefaultSolver = RecordedSolver


if __name__ == "__main__":
    if sys.argv[1:] == ["--control"]:
        control()
    else:
        if os.environ.get("AME_VARIANCE_DUAL"):
            retain_dual(os.environ["AME_VARIANCE_DUAL"])
        gram.conditioned_model = augmented
        gram.main()
