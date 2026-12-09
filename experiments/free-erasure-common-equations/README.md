# A common completion of the sampled six-copy equations

Start at a1a0894f604ded190c0dcdcae950206b46a111a0. Pin only the 105 coordinates of the rational free-erasure assignment. Ask whether the 30,000 archived antisymmetrizer rows and all their contraction radius bounds hold on one shared rational assignment. The previous audit completed the affected rows independently. Keep the seed 113006, row generator and width evaluator unchanged.

Use a single HiGHS linear program with rational inward radii and two nonnegative residual variables per nonempty equation. Minimize the sum of row-scaled residuals. If it proposes zero residual, recover a rational point using sparse elimination and test every equation and squared radius exactly. Try margin-free and interior near-zero rounds within the same budget. If the optimizer proposes positive residual, use its equality multipliers to propose a rational row combination. Only certify exclusion if that combination separates the pins by an exact outward radius bound. Check any separation independently in raw permutation labels. Verify an exact completion by replaying all original rows and widths without invoking the optimizer. Save the solution in sparse gzip form if recovered.

One process and numerical thread, at most 240 seconds wall time and 1 GiB. No additional random seed. The reflection, swap, Fourier and PPT constraints will still need a common lift. This test of sampled equations and individual radii is one intermediate step.

From the root run:

    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o /tmp/ame-common-equations-widths
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 240s prlimit --as=1073741824 python3 -B experiments/free-erasure-common-equations/check.py /tmp/ame-common-equations-widths /tmp/ame-common-equations.json /tmp/ame-common-equations.json.gz

Archive the script, exact report and any checkable witness or separator in this experiment directory.
