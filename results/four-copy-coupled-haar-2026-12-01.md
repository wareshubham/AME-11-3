# Coupled adjacent Haar search

The registered search activated all 27 Haar inequalities, including ten propagated adjacent-moment bounds and five exact rational directions. The first 125-second dual-simplex solve reached its time limit after 32,084 iterations. It returned neither a candidate basis nor a Farkas certificate. [Frozen output](../experiments/four-copy-coupled-haar-2026-12-01/result.json) · [Independent replay](../experiments/four-copy-coupled-haar-2026-12-01/independent-verification.json)

The master had 753 aggregate columns, 391 retained independent equations and 622 covariance cuts at that round. The detailed lift model had 10,282 columns and 2,927 active projection caps. The master timeout came before the detailed lift could be called. Both controls passed.

The independent replay reconstructed the active bounds, including the sign-dependent endpoint used in each rational directional inequality. It checked the archived row sets and classified the outcome as inconclusive. The frozen certificate-only replay exited with status 1 because the archive contained no terminal certificate. The search wrapper exited with status 0 after writing the full record of the solver timeout.

The search used 136.947 seconds and 198,840 KiB peak RSS. The independent replay used 3.553 seconds and 60,740 KiB peak RSS. [Registration and scope](../experiments/four-copy-coupled-haar-2026-12-01.manifest.json)
