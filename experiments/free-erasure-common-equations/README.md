# A common completion of the sampled six-copy equations

Start at a1a0894f604ded190c0dcdcae950206b46a111a0. Pin only the 105 coordinates of the rational free-erasure assignment. Ask whether the 30,000 archived antisymmetrizer rows and all their contraction radius bounds hold on one shared rational assignment. The previous audit completed the affected rows independently. Keep the seed 113006, row generator and width evaluator unchanged.

Use a single HiGHS linear program with rational inward radii and two nonnegative residual variables per nonempty equation. Minimize the sum of row-scaled residuals. If it proposes zero residual, recover a rational point using sparse elimination and test every equation and squared radius exactly. Try margin-free and interior near-zero rounds within the same budget. If the optimizer proposes positive residual, use its equality multipliers to propose a rational row combination. Only certify exclusion if that combination separates the pins by an exact outward radius bound. Check any separation independently in raw permutation labels. Verify an exact completion by replaying all original rows and widths without invoking the optimizer. Save the solution in sparse gzip form if recovered.

One process and numerical thread, at most 240 seconds wall time and 1 GiB. No additional random seed. The reflection, swap, Fourier and PPT constraints will still need a common lift. This test of sampled equations and individual radii is one intermediate step.

From the root run:

    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o /tmp/ame-common-equations-widths
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 240s prlimit --as=1073741824 python3 -B experiments/free-erasure-common-equations/check.py /tmp/ame-common-equations-widths /tmp/ame-common-equations.json /tmp/ame-common-equations.json.gz

Archive the script, exact report and any checkable witness or separator in this experiment directory.

## Exact outcome

A single rational assignment preserves all 105 pinned values, satisfies all 30,000 sampled rows, and meets the exact squared magnitude bound on all 64,338 coordinates. The reduced equations have rank 4,357. The first fit proposed zero residual with its inward radii tightened by one percent. Rational reconstruction at denominator 10^10 followed by exact sparse elimination recovered the assignment. The replay regenerates the equations and widths from the frozen evaluators and substitutes the published rationals without invoking HiGHS. [Exact results](result.json) · [Rational assignment](assignment.json.gz)

The row seed and sampler come from the [six-copy contraction experiment](../six-copy-contractions-2026-12-08/README.md). The construction of the radius certificates and sparse repair comes from Shub Ware's [contraction-order experiment](../six-copy-order-bounds/README.md). This closes the common-completion question for the sampled equations with individual radii. Reflection, swap, Fourier and PPT constraints have yet to be imposed on the same extension.

The archive stores pairs of a zero-based index and a rational string. Indices follow the sorted union of the nonconstant row keys and the 105 pinned keys. Omitted coordinates are zero. Its SHA-256 is b91b66d4d50007ca6fa7c9ee29ca56060a48b71d56ff63bc00c12326fac65b41. To replay it, append --verify to the registered command and replace the JSON and gzip paths with the corresponding files in this directory.

The proposal and exact reconstruction reproduced byte-for-byte with CPU affinity restricted to one core.
