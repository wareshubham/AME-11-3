# Four-copy search with active conditional Haar bounds

All three rounds recovered exact aggregate laws with the **12 conditional Haar inequalities active from round one**. Independent replay checked all aggregate equations and imposed inequalities. It found a rational lift exclusion for each law, checking every one of the 10,282 detailed columns with the tightened projection caps. The cuts exclude these three particular aggregate points from the detailed model. [Frozen result](../experiments/four-copy-haar-active-2026-12-01/result.json) · [Independent replay](../experiments/four-copy-haar-active-2026-12-01/independent-verification.json)

| Round | Nonzero aggregate masses | Covariance cuts imposed | Covariance blocks passed | Covariance blocks failed | Detailed lift |
| --- | ---: | ---: | ---: | ---: | --- |
| 1 | 615 | 622 | 149 | 63 | Exact exclusion |
| 2 | 624 | 685 | 150 | 62 | Exact exclusion |
| 3 | 666 | 747 | 154 | 58 | Exact exclusion |

The search used the registered fresh seed and finished in 206.575 seconds with a peak RSS of 304,772 KiB. Both controls and the frozen replay passed. The independent measurements reconstructed the three bases, tested all 212 covariance blocks, and recomputed the negative Farkas targets and nonnegative column sums. [Registration](../experiments/four-copy-haar-active-2026-12-01.manifest.json) · [Solver log](../experiments/four-copy-haar-active-2026-12-01/search.log.gz) · [Control output](../experiments/four-copy-haar-active-2026-12-01/haar-control.log) · [Frozen replay](../experiments/four-copy-haar-active-2026-12-01/replay.log)

## Coupled Haar increments

A supplementary derivation used Cauchy–Schwarz to couple the fourth moments at consecutive postselection sizes. It strictly tightens eight of the ten increment inequalities from seven through eleven sites. At seven sites, the normalized increment upper bound decreases from \(0.2900390625\) to \(0.055489863\), while the lower bound rises to \(0.011697533375\). **All three new aggregate laws violate the seven-site upper bound.** They also violate a rational direction obtained by using each law's actual previous fourth moment. The independent replay records the violated sites and exact directions. These inequalities were derived after the frozen search. [Derivation](../proofs/four-copy-conditional-cauchy.md) · [Exact supplementary audit](../experiments/four-copy-haar-active-2026-12-01/independent-verification.json)

The joint four-copy and Haar feasibility question and unrestricted AME(11,3) existence remain open.

Run the independent replay from the repository root with the pinned Python dependencies.

```bash
python3 -B experiments/verify_four_copy_harmonic_lift.py \
  experiments/four-copy-haar-active-2026-12-01/result.json --active-haar --cauchy-moments
```
