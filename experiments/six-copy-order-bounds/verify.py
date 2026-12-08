"""Verify a frozen moment assignment. No optimizer, pivots, or producer code."""
from collections import Counter
from fractions import Fraction
import gzip
from itertools import islice
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "handovers/six-copy-contractions"))
from search import backgrounds, relation


def main():
    with gzip.open(HERE/"assignment.json.gz", "rt") as source:
        entries = json.load(source)
    report = json.loads((HERE/"result.json").read_text())
    rows = [relation(bg, base) for bg,base in islice(backgrounds(113006),30000)]
    keys = sorted(set().union(*rows) - {()})
    size = len(keys)
    assert size == report["coordinates"]
    assert len(entries) == report["nonzero_witness_coordinates"]
    values = {(): Fraction(1)}
    for column, value in entries:
        assert type(column) is int and 0 <= column < size and keys[column] not in values
        values[keys[column]] = Fraction(value)
    for index,row in enumerate(rows):
        if sum(a * values.get(k,0) for k,a in row.items()):
            raise ValueError(f"Exact residual in row {index}")

    inputs = [" ".join(map(str,(k,len(word),*word))) for k,word in keys]
    run = subprocess.run([sys.argv[1]], input="\n".join(inputs)+"\n", text=True,
                         capture_output=True, check=True)
    powers = list(map(int,run.stdout.splitlines()))
    assert len(powers) == size
    assert dict(Counter(powers)) == {int(k):v for k,v in report["exponent_histogram"].items()}
    ratio = max(values.get(key,0)**2 * 3**e for key,e in zip(keys,powers))
    assert ratio <= 1 and ratio == Fraction(report["max_squared_ratio"])
    print(json.dumps(dict(checked_equations=len(rows), checked_coordinates=size,
                          max_squared_ratio=str(ratio), nonzero_residuals=0,
                          violated_order_bounds=0)))


if __name__ == "__main__":
    main()
