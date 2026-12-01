# Exact aggregate replay with the outer fourth bounds active

The corrected search found three rational aggregate laws satisfying all 27 Haar inequalities, the two non-strict outer fourth-moment bounds and the covariance directions active when each law was recovered. Independent replay checked all 212 covariance blocks for each law and certified three separate Farkas obstructions to lifting them to the detailed swap probabilities. Each certificate has a strictly negative target and nonnegative coefficients on all 10,282 detailed columns. [Frozen output](../experiments/four-copy-outer-fourth-retry-2026-12-01/result.json) · [Independent replay](../experiments/four-copy-outer-fourth-retry-2026-12-01/independent-verification.json)

| Round | Nonzero aggregate masses | Covariance cuts imposed | Failed covariance blocks | Exact detailed lift |
|---|---:|---:|---:|---|
| 1 | 548 | 465 | 87 | Excluded |
| 2 | 606 | 552 | 78 | Excluded |
| 3 | 631 | 630 | 68 | Excluded |

All three bases impose equality on the upper outer fourth-moment row, so their normalized outer moment is exactly \(1/3\). The [proved Fourier gap](../proofs/three_copy_tripartition_gap.md) and [Choi identity](../proofs/partial-transpose-fourth-moment.md) give the stricter universal inequality \(v<1/3-59049\cdot10^{-40}\). This separately excludes the same three aggregate laws. The active numerical model used the non-strict interval endpoint \(1/3\) and its proof certificates are scoped to that model. [Exact endpoint audit](../experiments/four-copy-outer-fourth-retry-2026-12-01/exact-endpoint-audit.json)

The [first run](four-copy-outer-fourth-active-2026-12-01.md) reached a numerical solution but could not submit its fractional feature coefficients to FLINT. This retry used integer feature coordinates with the exact common denominator in the row. The same inequalities were active. The frozen search took 87.855 seconds at 293,820 KiB peak RSS. The independent replay took 23.588 seconds at 118,844 KiB peak RSS. The controls and both replays exited successfully. [Registration and scope](../experiments/four-copy-outer-fourth-retry-2026-12-01.manifest.json)
