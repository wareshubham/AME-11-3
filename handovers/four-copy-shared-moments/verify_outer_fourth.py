"""Replay the outer fourth-moment audit using direct subset enumeration."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations
import json
from pathlib import Path
import sys
import four_copy_outer_fourth as outer
from four_copy_paired_swaps import OUTCOMES, build_model, twice_matrix_coefficients
from four_copy_pair_exchange import quotient
from four_copy_harmonic_lift import AggregateModel
from verify_four_copy_harmonic_lift import verify

prior = Path(sys.argv[1])
root = Path(sys.argv[2])
case = (2,3,1,0)
cycle = list(permutations(range(4))).index(case)
diagonal = tuple(Q(item,2) for item in twice_matrix_coefficients()[cycle])

@cache
def direct_weight(mixed):
    signs = (-1,) * mixed + (1,) * (10-mixed)
    total = sum((-1)**sum(signs[i] < 0 for i in subset)
                for subset in combinations(range(10),5))
    return Q(total, 11*252)

def direct_cell(count, irrep_coeffs):
    flag = sum(Q(x)*a for x,a in zip(count, irrep_coeffs, strict=True))
    mixed = sum(x for x, outcome in zip(count,OUTCOMES,strict=True) if outcome[1] in (1,2))
    return flag * direct_weight(mixed) if flag else Q(0)

averaged = tuple(-Q(1,3) if outcome[1] == 3 else a for a,outcome in zip(diagonal,OUTCOMES,strict=True))
detail = quotient(build_model(11))
aggregate = AggregateModel(detail)
assert all(outer.outer_fourth_cell(c) == direct_cell(c, diagonal) for c in detail.cells)
assert all(outer.outer_fourth_aggregate_cell(c) == direct_cell(c, averaged) for c in aggregate.cells)
outer.outer_fourth_aggregate_cell = lambda count: direct_cell(count, averaged)
replayed = verify(json.loads(prior.read_text()),active_haar=True,check_outer_fourth=True)
frozen = json.loads((root / "result.json").read_text())
assert replayed == frozen
results = [row["outer_fourth"] for row in replayed["rounds"]]
assert [row["verdict"] for row in results] == ["above","above","within"]
print(json.dumps({"detailed_columns_checked":len(detail.cells),
                  "aggregate_columns_checked":len(aggregate.cells),
                  "verified":replayed["verified"],"rounds":results},indent=2))
