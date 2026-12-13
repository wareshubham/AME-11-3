# Full sampled reflection completion of the supported joint witness

Start at 7676ba45f2ace047eacd21cbc45cb404b5ecd901. Hold its 896 Fourier, erasure and PPT values fixed. Introduce all coordinates needed for the 30,000 sampled equations, width bounds, 18,960 split Grams, 284 reflection signs, 445 closures and 3,960 signed-sector determinants. Use seed 113006 and unchanged evaluators.

Try at most two 45-second LP rounds with the archived polygon and secant fitter, first for the reflection, equation and width conditions and then adding signed sectors. Replay any rational completion with raw doubled and signed networks and exact substitution. If the sufficient fit fails, audit individual necessary reflection lower bounds and sampled equations for an exact outward-envelope obstruction. A failed numerical fit is inconclusive. Two-site projections are outside this run.

One core, one numerical thread, 1 GiB and 260 seconds. Build the usual mirror and width helpers. Run from the root:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 260s prlimit --as=1073741824 python3 -B experiments/joint-supported-full-positivity/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-supported-full.json /tmp/ame-supported-full.json.gz

Archive the strongest exact outcome and any numerical failures.

## Result

The 896 fixed values from [7676ba4](../joint-fourier-fixed-support-positivity/result.json) have no completion through the sampled antisymmetrizer equations and reflection closures. The outward interval audit tightened 393 diagonal bounds and excluded 51 sampled row occurrences. Both sufficient LP fits also returned infeasible.

A single equation and closure suffice to exclude the fixed point. Let $x_j$ denote the moment with key $(4,(0,0,0,0,0,7,7,9,9,9,j))$. Raw sample 29, indexed from zero, gives

$$
1+3^{14}(x_{16}-2x_{17}-x_{18}+x_{23})=0.
$$

An independent raw reflection closure gives $x_{23}\geq 3^{-15}$ by closing to the normalized constant. Therefore

$$
x_{16}-2x_{17}-x_{18}\leq -4/3^{15}.
$$

At the archived pins the left-hand side of the sampled equation is at least $177187327/3000000000>0$. This certificate uses three pinned moments, one omitted moment, and normalization. It requires zero width bounds and zero signed-sector determinants. The same affine inequality is necessary when the three moments are free. The unrestricted AME(11,3) existence question remains open.

Replay the full interval audit and independently reduce the example's raw signed network and reflection closure using the archived raw evaluators from `three-copy-boundary-swaps` and `free-erasure-lift-audit`.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 90s prlimit --as=1073741824 python3 -B experiments/joint-supported-full-positivity/verify_obstruction.py /tmp/ame-two-lift-widths /tmp/ame-supported-obstruction.json

The replay scans the same 30,000 sample occurrences. [Fit diagnostics](result.json) and [exact contradiction](obstruction.json).
