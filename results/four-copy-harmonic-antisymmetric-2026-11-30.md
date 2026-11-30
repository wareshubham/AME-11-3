# Harmonic model with antisymmetric references

The bounded HiGHS dual-simplex run reached its 260-second solver limit after 11,153 iterations. It returned no primal basis or dual certificate. This leaves feasibility of the four-copy relaxation unresolved.

The linked program used 10,282 detailed probability columns and 753 aggregate mass columns. The exact feature row rank was 379. Linking the aggregate columns reduced the total sparse nonzeros from 2,458,266 to 694,213. The outer process exited with status zero after 273.932 seconds and used 393,272 KiB peak RSS.

An exact replay reconstructed the preceding 1,514-cell rational law, averaged it under exchange of the copy pairs, and directly summed outcome counts within each sign shape. The resulting law violated all 210 expanded antisymmetric-reference equations and all 114 orbit equations. This rejects the preceding law under the strengthened constraints.

- [Registered parameters and frozen input](../experiments/four-copy-harmonic-antisymmetric-2026-11-30.manifest.json)
- [Structured solver result](../experiments/four-copy-harmonic-antisymmetric-2026-11-30/result.json)
- [Independent arithmetic and solver log](../experiments/four-copy-harmonic-antisymmetric-2026-11-30/independent-verification.json), [replay script](../experiments/four-copy-harmonic-antisymmetric-2026-11-30/replay.py), [compressed log](../experiments/four-copy-harmonic-antisymmetric-2026-11-30/search.log.gz)
- [Derivation of the reference equations](../proofs/four-copy-antisymmetric-reference.md)

The direct audit can be reproduced from the repository root with the archived replay script. Set `PYTHONPATH` to include `experiments` and install the pinned `python-flint` dependency. The audit uses the solver result only to compare the recorded counts and labels.

```bash
PYTHONPATH=experiments python -B experiments/four-copy-harmonic-antisymmetric-2026-11-30/replay.py \
  experiments/four-copy-postselection-scaled-2026-11-30/result.json \
  experiments/four-copy-harmonic-antisymmetric-2026-11-30/result.json
```
