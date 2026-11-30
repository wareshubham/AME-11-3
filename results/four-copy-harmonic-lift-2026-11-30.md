# Four-copy harmonic aggregates and detailed lifts

The three-round test recovered three exact rational aggregate laws. All three failed the complete covariance audit, and each point was independently proved to have no detailed lift. The exact lift certificates give three necessary inequalities for future aggregate laws. Feasibility of the full four-copy relaxation remains open.

| Round | Nonzero aggregate masses | Covariance cuts imposed | Earlier lift cuts imposed | Failing covariance blocks | Detailed lift |
| --- | ---: | ---: | ---: | ---: | --- |
| 1 | 593 | 622 | 0 | 70 of 212 | Exact exclusion |
| 2 | 638 | 692 | 1 | 68 of 212 | Exact exclusion |
| 3 | 642 | 760 | 2 | 59 of 212 | Exact exclusion |

The search used 753 aggregate cells and 10,282 detailed cells. For each basis, independent arithmetic reconstructed its nonnegative masses, checked the exact equations and imposed inequalities, and tested all 212 blocks by rational Schur complements. For each lift dual it checked the multiplier signs, all 10,282 column sums, and the negative rational target. Each column minimum was zero. The cut reconstructed from each dual rejects its originating aggregate point by exactly the negation of the dual target. The third cut was generated in the last round. [Basis and dual certificates](../experiments/four-copy-harmonic-lift-2026-11-30/result.json) · [Independent replay](../experiments/four-copy-harmonic-lift-2026-11-30/independent-verification.json)

The frozen search and its certificate replay exited successfully. The search took 134.940 seconds and peaked at 279,940 KiB RSS. Its controls included a known four-qutrit AME state, an exact lift with a zero aggregate mass, and an intentionally infeasible lift. [Registration](../experiments/four-copy-harmonic-lift-2026-11-30.manifest.json) · [Search log](../experiments/four-copy-harmonic-lift-2026-11-30/search.log.gz) · [Control log](../experiments/four-copy-harmonic-lift-2026-11-30/control.log.gz)

A supplementary calculation derived 152 one-site spectral inequalities from complementary swap words. It strictly tightened 122 of the original entrywise bounds. All three aggregate laws passed these bounds. This calculation used the archived laws after the frozen search. [Spectral derivation](../proofs/four-copy-reference-spectral.md)

Run the independent replay from the repository root with the pinned Python dependencies installed.

```bash
python3 -B experiments/verify_four_copy_harmonic_lift.py \
  experiments/four-copy-harmonic-lift-2026-11-30/result.json
```
