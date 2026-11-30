"""Verify the frozen four-copy contraction result with independently reduced rows."""

import argparse
from fractions import Fraction
import json
from math import gcd
from pathlib import Path
import re
import subprocess

from verify_four_copy_background_count import background_orbits


def read_row(line):
    tokens = iter(map(int, line.split()))
    return dict(zip(tokens, tokens, strict=True))


def add_scaled(row, source, factor):
    for key, coefficient in source.items():
        value = row.get(key, 0) + factor * coefficient
        if value:
            row[key] = value
        else:
            row.pop(key, None)


def primitive(row, lead):
    divisor = gcd(*row.values())
    if row[lead] < 0:
        divisor = -divisor
    if divisor != 1:
        return {key: value // divisor for key, value in row.items()}
    return row


class IntegerElimination:
    """Eliminate exact rows using integer multiples and primitive pivots."""

    def __init__(self):
        self.pivots = {}

    def add(self, row):
        while row:
            key = max(row)
            if key == 0:
                raise ValueError(f"Exact replay reduced a row to the nonzero constant {row[key]}")
            previous = self.pivots.get(key)
            if previous is None:
                self.pivots[key] = primitive(row, key)
                return
            divisor = gcd(row[key], previous[key])
            left = previous[key] // divisor
            right = row[key] // divisor
            if left != 1:
                row = {column: left * coefficient for column, coefficient in row.items()}
            add_scaled(row, previous, -right)
            if row and max(abs(value).bit_length() for value in row.values()) > 256:
                row = primitive(row, max(row))


def verify_consistency(executable, saved):
    sites, dimension = saved["n"], saved["d"]
    support = saved["background_support_limit"]
    expected = sum(background_orbits(dimension + 1, sites - 1)[:support + 1])
    elimination = IntegerElimination()
    count = 0
    args = [str(executable), str(sites), str(dimension), str(support)]
    with subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as process:
        try:
            for count, line in enumerate(process.stdout, 1):
                elimination.add(read_row(line))
                if count % 2000 == 0:
                    print(f"replayed={count} pivots={len(elimination.pivots)}", flush=True)
            details = process.stderr.read().strip()
        except BaseException:
            process.kill()
            raise
        if process.wait():
            raise ValueError(f"Row generation failed: {details}")
    tally = re.fullmatch(r"normalized=(\d+) distinct=(\d+)", details)
    if tally is None or int(tally[2]) != count or count != expected or count != saved["distinct"]:
        raise ValueError(f"Independent background count disagrees: {details}, expected {expected}")
    rank = len(elimination.pivots)
    if rank != saved["pivots"]:
        raise ValueError(f"Independent exact rank {rank} disagrees with {saved['pivots']}")
    return {"verified": "consistent_in_tested_system", "rank": rank, "distinct": count,
            "normalized_backgrounds": int(tally[1]), "burnside_orbits": expected}


def verify_contradiction(executable, saved):
    sites, dimension = saved["n"], saved["d"]
    terms = saved["terms"]
    words = "".join(" ".join(map(str, word)) + "\n" for word, _ in terms)
    args = [str(executable), str(sites), str(dimension), "terms"]
    result = subprocess.run(args, input=words, capture_output=True, text=True, check=True)
    total = {}
    for (_, factor), line in zip(terms, result.stdout.splitlines(), strict=True):
        add_scaled(total, read_row(line), Fraction(factor))
    if set(total) != {0}:
        raise ValueError("Signed combination did not reduce to a nonzero constant")
    constant = total[0] / dimension**((sites // 2) * (dimension + 1))
    if constant != Fraction(saved["constant"]):
        raise ValueError(f"Independent exact constant {constant} disagrees with {saved['constant']}")
    return {"verified": "candidate_contradiction", "constant": str(constant), "terms": len(terms)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows_executable", type=Path)
    parser.add_argument("result", type=Path)
    args = parser.parse_args()
    saved = json.loads(args.result.read_text())
    executable = args.rows_executable.resolve()
    if saved["status"] == "consistent_in_tested_system":
        check = verify_consistency(executable, saved)
    elif saved["status"] == "candidate_contradiction":
        check = verify_contradiction(executable, saved)
    else:
        raise ValueError("The archived result has no replayable final status")
    print(json.dumps(check))


if __name__ == "__main__":
    main()
