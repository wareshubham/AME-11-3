# Certified harmonic continuation

The resumed search recovered one new exact aggregate law and a fourth exact lift exclusion. The new law has 652 nonzero aggregate masses and fails **57 of 212 covariance blocks**. All 152 one-site spectral inequalities pass. The lift dual has nonnegative coefficients on all 10,282 detailed columns and a strictly negative rational target. It yields a necessary inequality for subsequent aggregate laws. [Exact basis and dual](../experiments/four-copy-harmonic-resume-2026-11-30/result.json) · [Independent replay](../experiments/four-copy-harmonic-resume-2026-11-30/independent-verification.json)

The first solve continued from the three [archived rounds](four-copy-harmonic-lift-2026-11-30.md) with 819 covariance cuts and three previously verified lift cuts. The run imposed the tightened one-site right-hand sides starting at round four. Round five retained 876 covariance cuts and all four lift cuts. Its dual-simplex solve reached the 125-second limit after 48,681 iterations, ending the run without another basis or dual. Feasibility of the full four-copy relaxation remains open. [Registration](../experiments/four-copy-harmonic-resume-2026-11-30.manifest.json) · [Compressed search log](../experiments/four-copy-harmonic-resume-2026-11-30/search.log.gz)

The search used 169.283 seconds of wall time and 254,112 KiB peak RSS. The full evaluator replay and independent rational replay checked the old rounds under their archived bounds and the new round under the spectral bounds. The independent replay can be reproduced from the repository root with the pinned Python dependencies.

```bash
python3 -B experiments/verify_four_copy_harmonic_lift.py \
  experiments/four-copy-harmonic-resume-2026-11-30/result.json
```
