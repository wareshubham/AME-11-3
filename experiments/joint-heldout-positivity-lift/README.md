# Joint lift with second-sample split and reflection positivity

Start at 9f3020112dd59e93961ff01704a577e690ed518d. Fix the 896 shared values and retain both equation samples, the original split, reflection, signed-sector and two-site tests, the 126,422 shared-center splits, and width bounds. Add the 3,055 distinct second-sample split tests, 80 reflection signs and 126 reflection closures from the exact positivity audit. Preserve that audit’s center selection. Use the last joint exact point as the projection anchor and reuse the buffered polygon, expanded box, signed-sector cushion and adaptive two-site supports. Replay the new split and closure tests through independently reduced raw networks and all archived checks by exact arithmetic.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds. At most three 45-second LP calls within the wall budget. Numerical failure is inconclusive.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-heldout-positivity-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-heldout-positivity-lift.json /tmp/ame-heldout-positivity-lift.json.gz

Archive exact replay or bounded diagnostics.

## Verified outcome

One rational assignment on 144,214 coordinates preserves all 896 shared values and satisfies both equation samples. Independent replay passes the 3,055 new split tests, 80 new reflection signs and 126 new closures, as well as all earlier sampled checks. These include the 126,422 shared-center splits, 18,960 original sampled splits, 3,960 signed-sector determinants and all 180 two-site projections with positive minimum slack. [Exact assignment](assignment.json.gz) · [Replay and fit diagnostics](result.json)

The first LP proposal gave two failed determinants in its best rational recovery. The resumed run reproduced that proposal, recorded the two offending cones and added four cushioned linear bounds. The third LP call gave an exact recovery without any violations. The fit reuses the [previous joint fitter](../joint-heldout-full-sampled-positivity/README.md) and the new test family from the [second-sample audit](../joint-heldout-positivity-audit/README.md), which uses Shub Ware's split and reflection reductions.

The gzip indices follow the sorted union of the preceding joint keys and the 242 newly used diagonal keys. Missing indices represent zero. The SHA-256 is `9820a0eeac2010831ce42aebb451020ae454d2cb7985f8837dbc76d7c363b022`. Append `--verify` to the registered command and use the archived paths for optimizer-free replay. Realization by one normalized pure eleven-qutrit state satisfying all 462 five-site marginal identities remains open.
