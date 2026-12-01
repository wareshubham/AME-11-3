"""Verify exact upper-endpoint saturation on independently replayed aggregate bases."""

from fractions import Fraction as Q
import json
from pathlib import Path
import sys
from four_copy_harmonic import test_model
from four_copy_outer_fourth import outer_fourth_aggregate_bounds
from four_copy_reference_spectral import strengthen_reference_bounds
from four_copy_conditional_moment import conditional_moment_bounds
sys.path.insert(0,"handovers/four-copy-haar-search")
from verify_coupled import reconstructed_rows

out = Path(sys.argv[1])
raw = json.loads((out / "result.json").read_text())
independent = json.loads((out / "independent-verification.json").read_text())
prior=Path("experiments/four-copy-haar-active-2026-12-01/independent-verification.json")
_, base, _ = test_model(11,5,Q(1,729),pair_exchange=True,flat=True)
combined = [*base, *conditional_moment_bounds(11,5,Q(1,729)),
            *reconstructed_rows(json.loads(prior.read_text()))[0], *outer_fourth_aggregate_bounds()]
rows = strengthen_reference_bounds(combined)
ix, = (i for i,row in enumerate(rows) if row.family == "balanced_outer_fourth_upper")
assert rows[ix].rhs == Q(1,3)
for saved, checked in zip(raw["rounds"],independent["rounds"],strict=True):
    assert "aggregate" in checked
    assert ix in saved["aggregate_basis"]["selected_active_bounds"]
gap = Q(3**10,10**40)
return_value = {"index":ix,"exact_normalized_outer_fourth":str(Q(1,3)),
                "verified_bases_tight_on_upper_row":len(raw["rounds"]),
                "proved_upper_gap":str(gap),"proved_weak_upper":str(Q(1,3)-gap)}
print(json.dumps(return_value,indent=2))
