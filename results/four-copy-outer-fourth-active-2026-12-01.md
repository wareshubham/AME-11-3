# First search with the outer fourth-moment rows active

The 753-column master included all 27 Haar inequalities, the two outer fourth-moment bounds and 465 coordinate covariance cuts. The numerical solver reached an optimal feasibility solution after 1,715 iterations in 1.18 seconds. Exact recovery then stopped because the new feature used a Python fraction where the existing FLINT basis builder requires integer coefficients. The search produced no rational basis or Farkas certificate. [Frozen registration](../experiments/four-copy-outer-fourth-active-2026-12-01.manifest.json) · [Archived solver log](../experiments/four-copy-outer-fourth-active-2026-12-01/search.log.gz)

The required fix represents the new feature by its integer numerator and puts the common denominator into the exact linear row. This is the same inequality in the original mass coordinates. The two controls passed. The measured search returned exit code 1 after 6.257 seconds and used 159,996 KiB peak RSS.
