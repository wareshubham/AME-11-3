# Free joint model with all supported sampled reflection and swap tests

Start at 414ee02ccd4085390e8c5e98e7eb866851868b17. Release the 896 Fourier, erasure and PPT moments, retaining the two exact affine equations and all 146 retained radius projections. Add every earlier sampled split, reflection sign, closure and signed-sector constraint expressible on these coordinates. Use the frozen seed 113006 and unchanged contractions. Deduplicate identical blocks. Fit exact affine Gram forms by Clarabel 0.11.1, with the same rational substitution for the two shared equations. Verify all original inequalities by rational arithmetic using independently reduced sampled diagrams and the archived Fourier, spectral and PPT replays. A numerical result alone is inconclusive. Constraints requiring omitted terminal coordinates remain outside this fit.

One core, one numerical thread, 1 GiB of address space, 270 seconds wall time. Build the usual mirror and width helpers. From the root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 270s prlimit --as=1073741824 python3 -B experiments/joint-fourier-fixed-support-positivity/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-fourier-supported.json

Archive the exact result and replay.

## Verified outcome

One rational assignment on 896 coordinates satisfies both exact affine identities, all 146 retained projected inequalities, all 2,048 shared Fourier blocks, both erasure Grams and all 303 three-copy positivity blocks. The independently reduced sampled checks verify 1,897 split Grams, 32 reflection squares, 42 closures and 2,272 signed determinants on those same coordinates. The previous fixed-entry obstructions disappear when the shared moments can vary. [Exact assignment and replay](result.json)

The numerical max-margin was slightly negative at solver tolerance. The first rational reconstruction passed exact substitution on every tested block and magnitude radius. The optimizer-free replay independently rebuilds the doubled split and signed-swap networks and verifies their original inequalities. Run with --verify and the published report path.

The calculation reuses Shub Ware's [sampled split](../six-copy-split-cones/README.md), [signed sector](../joint-single-site-sectors/README.md) and [shared Fourier](../four-copy-shared-boundary/README.md) constructions together with the [complete affine projection](../joint-fourier-exact-row-projection/README.md). A common extension satisfying all equations and Grams involving omitted moments remains open.
