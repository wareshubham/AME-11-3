# Full sampled reflection completion of the supported joint witness

Start at 7676ba45f2ace047eacd21cbc45cb404b5ecd901. Hold its 896 Fourier, erasure and PPT values fixed. Introduce all coordinates needed for the 30,000 sampled equations, width bounds, 18,960 split Grams, 284 reflection signs, 445 closures and 3,960 signed-sector determinants. Use seed 113006 and unchanged evaluators.

Try at most two 45-second LP rounds with the archived polygon and secant fitter, first for the reflection, equation and width conditions and then adding signed sectors. Replay any rational completion with raw doubled and signed networks and exact substitution. If the sufficient fit fails, audit individual necessary reflection lower bounds and sampled equations for an exact outward-envelope obstruction. A failed numerical fit is inconclusive. Two-site projections are outside this run.

One core, one numerical thread, 1 GiB and 260 seconds. Build the usual mirror and width helpers. Run from the root:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 260s prlimit --as=1073741824 python3 -B experiments/joint-supported-full-positivity/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-supported-full.json /tmp/ame-supported-full.json.gz

Archive the strongest exact outcome and any numerical failures.
