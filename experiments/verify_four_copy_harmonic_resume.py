"""Check exact continuation on the archived eleven-qutrit harmonic lift run."""

from fractions import Fraction as Q
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import four_copy_harmonic_lift as lift
from four_copy_reference_spectral import strengthen_reference_bounds


def main():
    archive = Path(__file__).parent / "four-copy-harmonic-lift-2026-11-30" / "result.json"
    old = json.loads(archive.read_text())
    base = lift.build_model(11)
    detailed = lift.AntisymmetricReferenceModel(lift.quotient(base))
    aggregate = lift.AggregateModel(detailed)
    equalities, bounds, blocks = lift.test_model(11, 5, Q(1, 729), pair_exchange=True, flat=True)
    tight = strengthen_reference_bounds(bounds)

    def check_solver(model, eq, current, *_args, **_kwargs):
        assert model is aggregate and eq == equalities
        assert current[:len(tight)] == tight
        assert sum(a.rhs != b.rhs for a, b in zip(tight, bounds, strict=True)) == 122
        assert [row.label for row in current[-3:]] == [(1,), (2,), (3,)]
        assert all(row.family == "detailed_lift" for row in current[-3:])
        assert sum(row.family == "covariance_cut" for row in current) == 819
        return None, None, {"solver_status": 1, "solver_message": "Controlled time limit"}

    with TemporaryDirectory() as tmp, patch.object(lift, "find_law", side_effect=check_solver) as solve:
        out = Path(tmp) / "checkpoint.json"
        lift.run(base, detailed, aggregate, equalities, bounds, blocks, None, out, 1, 1, "highs-ds", 1e-8,
                 resume=archive, reference_spectral=True)
        data = json.loads(out.read_text())
        assert solve.call_count == 1
        assert data["rounds"][:3] == old["rounds"] and len(data["rounds"]) == 4
        assert data["resumed_rounds"] == 3 and data["reference_spectral_from"] == 4
        assert lift.verify(base, detailed, aggregate, equalities, bounds, blocks, data) == old["status"]
    print("Exact three-cut continuation and spectral-bound regression passed.")


if __name__ == "__main__":
    main()
