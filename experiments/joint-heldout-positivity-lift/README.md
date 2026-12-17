# Joint lift with second-sample split and reflection positivity

Start at 9f3020112dd59e93961ff01704a577e690ed518d. Fix the 896 shared values and retain both equation samples, the original split, reflection, signed-sector and two-site tests, the 126,422 shared-center splits, and width bounds. Add the 3,055 distinct second-sample split tests, 80 reflection signs and 126 reflection closures from the exact positivity audit. Preserve that audit’s center selection. Use the last joint exact point as the projection anchor and reuse the buffered polygon, expanded box, signed-sector cushion and adaptive two-site supports. Replay the new split and closure tests through independently reduced raw networks and all archived checks by exact arithmetic.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds. At most three 45-second LP calls within the wall budget. Numerical failure is inconclusive.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-heldout-positivity-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-heldout-positivity-lift.json /tmp/ame-heldout-positivity-lift.json.gz

Archive exact replay or bounded diagnostics.
