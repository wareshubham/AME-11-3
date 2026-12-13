# Free joint model with all supported sampled reflection and swap tests

Start at 414ee02ccd4085390e8c5e98e7eb866851868b17. Release the 896 Fourier, erasure and PPT moments, retaining the two exact affine equations and all 146 retained radius projections. Add every earlier sampled split, reflection sign, closure and signed-sector constraint expressible on these coordinates. Use the frozen seed 113006 and unchanged contractions. Deduplicate identical blocks. Fit exact affine Gram forms by Clarabel 0.11.1, with the same rational substitution for the two shared equations. Verify all original inequalities by rational arithmetic using independently reduced sampled diagrams and the archived Fourier, spectral and PPT replays. A numerical result alone is inconclusive. Constraints requiring omitted terminal coordinates remain outside this fit.

One core, one numerical thread, 1 GiB of address space, 270 seconds wall time. Build the usual mirror and width helpers. From the root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 270s prlimit --as=1073741824 python3 -B experiments/joint-fourier-fixed-support-positivity/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-fourier-supported.json

Archive the exact result and replay.
