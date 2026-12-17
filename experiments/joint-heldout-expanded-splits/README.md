# Combined equations through the expanded split and reflection tests

Start at 0886b400fac28cf59a3bcce6417103a6f2f6f9e2. Preserve the 896 shared Fourier, erasure and PPT values. Impose both 30,000-occurrence equation samples and all width bounds, plus the ordinary sampled split and reflection tests of the original seed and the 126,422 shared-center splits. Reuse the buffered sampled polygon, expanded split box and equation-only rational recovery of a66a9d9. Allow one 45-second LP. Replay all original tests and both equation samples exactly, including independent raw checks of the published held-out counterexamples. Signed sectors, two-site projections, and reflection tests newly centered on the second sample are outside this experiment.

Seeds 113006 and 113007, one core, one numerical thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-heldout-expanded-splits/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-heldout-expanded.json /tmp/ame-heldout-expanded.json.gz

Archive exact recovery and replay counts, or bounded diagnostics. Numerical failures are inconclusive.
