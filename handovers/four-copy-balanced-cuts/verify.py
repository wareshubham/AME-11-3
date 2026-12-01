"""Replay balanced-cut keys, rank evidence and finite spectral trials."""

import argparse
from fractions import Fraction as Q
from itertools import combinations, permutations
import json
from math import prod
from pathlib import Path
import subprocess


OUTER = 243


def key_records(reducer):
    permutations4 = list(permutations(range(4)))
    words, labels = [], []
    for order in (3, 4):
        forward = tuple((j+1) % order if j < order else j for j in range(4))
        inverse = tuple(forward.index(j) for j in range(4))
        for left in (1, 5):
            words.append([permutations4.index(forward)] * left + [0] * (6-left)
                         + [permutations4.index(inverse)] * 5)
            labels.append((order, left))
    payload = "".join(" ".join(map(str, word)) + "\n" for word in words)
    reduced = subprocess.check_output([str(reducer.resolve()), "11", "3", "reduce"],
                                      input=payload, text=True)
    records = {}
    for pair, line in zip(labels, reduced.splitlines(), strict=True):
        key, power = map(int, line.split())
        records[pair] = {"raw_key": key, "trace_factor": str(Q(1, 3**power))}
    indices = sorted({item["raw_key"] for item in records.values()} - {0})
    for data in records.values():
        data["column"] = indices.index(data["raw_key"]) + 1 if data["raw_key"] else 0
    return records, indices


def determinant(matrix):
    n = len(matrix)
    return sum((-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
               * prod(matrix[i][j] for i,j in enumerate(p)) for p in permutations(range(n)))


def positive_minors(moments):
    matrices = [
        [[moments[i+j] for j in range(3)] for i in range(3)],
        [[moments[i+j]+moments[i+j+1] for j in range(2)] for i in range(2)],
        [[moments[i+j]-moments[i+j+1] for j in range(2)] for i in range(2)],
        [[moments[i+j]-moments[i+j+2] for j in range(2)] for i in range(2)],
    ]
    minors = []
    for matrix in matrices:
        for size in range(1,len(matrix)+1):
            for indices in combinations(range(len(matrix)), size):
                minors.append(determinant([[matrix[i][j] for j in indices] for i in indices]))
    if any(value < 0 for value in minors):
        raise ValueError("A moment or localizing principal minor is negative")
    return len(minors)


def spectra(dimension):
    # All multiplicities are integers on each of the two actual dimensions.
    extreme = 5*dimension//27
    half = 16*dimension//27
    entries = [(Q(-1), (extreme-135)//2), (-Q(1,2), (half-216)//2),
               (Q(0), dimension-extreme-half), (Q(1,2), (half+216)//2), (Q(1), (extreme+135)//2)]
    if sum(count for _, count in entries) != dimension or any(count < 0 for _, count in entries):
        raise ValueError("Wrong finite spectral multiplicities")
    return entries


def physical_trial():
    weight = Q(2, 3)
    cubic = weight/3
    small_fourth = weight/3 + (1-weight)/6
    # Traceless Gram is a mixture of a rank-two dephasing projector and I/4.
    defect = 3 - (1 + 2*(weight+(1-weight)/4)**2 + 6*((1-weight)/4)**2)
    large_fourth = (3-defect)/9
    if not Q(1,6) <= large_fourth <= Q(1,6)+216*cubic:
        raise ValueError("Physical trial violates the new cross-cut bound")
    return {1: [Q(1), Q(1,3), Q(1,3), cubic, small_fourth],
            5: [Q(1), Q(1,OUTER), Q(1,3), 3*cubic/OUTER, large_fourth]}, defect


def verify(reducer, report, rank=None):
    records, keys = key_records(reducer)
    trials = {0: Q(1)}
    physical = {0: Q(1)}
    physical_moments, gram_defect = physical_trial()
    verified = {}
    for item in report["moments"]:
        left, order = item["left_sites"], item["order"]
        dimension = 3*OUTER if left == 1 else OUTER**2
        data = records[order, left]
        if (item["column"], item["trace_factor"]) != (data["column"], data["trace_factor"]):
            raise ValueError("Independent C++ word reduction disagrees")
        entries = spectra(dimension)
        moments = [sum(count*value**k for value,count in entries)/dimension for k in range(5)]
        if moments != [Q(1), Q(OUTER, dimension), Q(1,3), Q(2*OUTER, 3*dimension), Q(2,9)]:
            raise ValueError("Finite spectra have incorrect moments")
        trial = moments[order]*dimension/(OUTER**order*Q(item["trace_factor"]))
        if trial != Q(item["trial_value"]) or trials.get(item["column"], trial) != trial:
            raise ValueError("The finite spectra disagree with the projected moment normalization")
        trials[item["column"]] = trial
        physical_value = physical_moments[left][order]*dimension/(OUTER**order*Q(item["trace_factor"]))
        if physical.get(item["column"], physical_value) != physical_value:
            raise ValueError("Physical trial has inconsistent unnormalized moments")
        physical[item["column"]] = physical_value
        verified[left] = {"dimension": dimension, "spectrum": [[str(v), n] for v,n in entries],
                          "moments": list(map(str, moments)), "nonnegative_minors": positive_minors(moments)}
    if len(report["moments"]) != 4 or len(keys) != 3:
        raise ValueError("Expected four moment words and three distinct retained keys")
    if Q(verified[1]["moments"][3])*verified[1]["dimension"] != Q(verified[5]["moments"][3])*verified[5]["dimension"]:
        raise ValueError("Unnormalized cubic traces differ")
    compatible = all(sum(Q(value)*trials[int(key)] for key,value in row.items()) == 0
                     for row in report["projected_rows"])
    if compatible != report["trial_passes"]:
        raise ValueError("Trial verdict differs")
    output = {"moment_keys": [{"order": order, "left_sites": left, **data} for (order,left),data in records.items()],
              "spectra": verified, "trial_passes": compatible}
    output["physical_balanced_trial"] = {
        "moments": {left: list(map(str, values)) for left, values in physical_moments.items()},
        "nonnegative_minors": {left: positive_minors(values) for left, values in physical_moments.items()},
        "gram_defect": str(gram_defect),
        "trial_passes": all(sum(Q(value)*physical[int(key)] for key,value in row.items()) == 0
                            for row in report["projected_rows"]),
    }
    if rank is not None:
        if (rank["backgrounds"], rank["omitted_columns"]) != (report["backgrounds"], 1 + len(keys)):
            raise ValueError("The modular audit has different coverage or column projection")
        nullity_upper = report["rank"] - rank["rank"]
        if nullity_upper != len(report["projected_rows"]) or nullity_upper < 0:
            raise ValueError("The modular lower bound does not certify projection completeness")
        output["projected_row_dimension_upper"] = nullity_upper
        output["modular_rank_after_omission"] = rank["rank"]
    return output


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("reducer", type=Path)
    cli.add_argument("projection", type=Path)
    cli.add_argument("--rank", type=Path)
    args = cli.parse_args()
    saved = json.loads(args.projection.read_text())
    rank = json.loads(args.rank.read_text()) if args.rank else None
    print(json.dumps(verify(args.reducer, saved, rank), indent=2))
