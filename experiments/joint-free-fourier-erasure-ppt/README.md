# Free shared Fourier, erasure and PPT moments

Start at 5f5c5a68938a679fe6e36ab137a5c96f47d044a1. Release all archived moment pins. Use a single keyed assignment for the 818 shared Fourier coordinates and the 123 spectral, erasure and three-copy PPT coordinates. Keep the original width bounds, both erasure Grams, all earlier spectral and fractional checks, the 303 positivity blocks, and all 2,048 Fourier masks. The constant moment is one.

Use Clarabel 0.11.1 to propose a common point or a dual direction. Keep structurally zero rows compressed as in the frozen fitting code. Scale each affine block by a positive rational constant, and retain the scaling for any exact dual. Recover rational values and check every block with independent raw Fourier gluing and principal minors, the original erasure Gram formulas and the original PPT replay. Use exact widths and exact outward envelopes for any claimed dual. A numerical solution alone is inconclusive. The full sampled equations and their additional Grams are outside this run.

No additional seed. One core and one numerical thread, 1 GiB of memory and 270 seconds wall time. Build the width helper as in the preceding experiment. Run from the root:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 270s prlimit --as=1073741824 python3 -B experiments/joint-free-fourier-erasure-ppt/run.py /tmp/ame-two-lift-widths /tmp/ame-free-fourier-ppt.json

Archive the outcome, rational assignment or exact separator and the independent replay.

## Verified outcome

One rational assignment on 896 contraction coordinates satisfies all three models with the shared entries free. The union contains 45 common coordinates. The first rational reconstruction at denominator 10^9 passed every block and width check. The independent replay verifies all 2,048 Fourier blocks by 9,920 principal minors of the 320 representatives, all 1,241 principal minors of the 303 original and transposed three-copy blocks, and all 139 erasure principal minors. It also checks the 360 earlier spectral blocks, all 36 fractional-mass endpoints, the five full-support inequalities and all 896 width bounds. [Exact assignment and replay](result.json)

The Fourier model and raw gluing follow Shub Ware's [shared-boundary experiment](../four-copy-shared-boundary/README.md). The Schur transform and PPT checks come from the [positivity bridge](../three-copy-positivity-bridge/README.md). The earlier joint erasure–PPT calculation supplies the [spectral and erasure replay](../joint-erasure-ppt/README.md).

To replay without optimization, append --verify to the command and use the archived result.json. The sampled contraction equations, split and swap Grams and eventual tensor realization still require a common extension of these moments.
