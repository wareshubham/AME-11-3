# Joint lift through the supported degree-four swap Grams

Start at 1fc9e0fc3f1fd014f10673c1c067cf2c18586f57. Keep the 896 shared values fixed and use the same 144,293 coordinates. Add the 180 degree-four projections on the 53,535 available four-site overlaps and all lower overlaps. Use exact quadratic trial vectors to form linear supports. Cushion failed projections by a quarter of their diagonal and guard passing projections with slack below a fraction 1/128 of their diagonal. Retain all earlier tests, including the complete degree-three projections. Reuse the existing split and signed-sector cushions and anchored LP. At most six 45-second calls in a 295-second wall budget. Replay any retained candidate with independent raw networks and exact Gram bounds. Numerical failure is inconclusive.

Seeds 113006 and 113007, one core, one thread and 2 GiB.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-four-site-swap-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-four-site-lift.json /tmp/ame-four-site-lift.json.gz

Archive verified recovery or bounded diagnostics.

## Bounded outcome

The initial assignment reproduced the 61 exact degree-four violations in the prior audit. Over six LP calls, the recovered points had 42, 28, 19, 17, 15 and nine degree-four failures. The final recovery still had one coupled triple failure. No candidate with a lower degree-four failure count preserved every earlier test. [Exact recovery diagnostics](result.json)

The fit uses the [degree-four Walsh bound and raw audit](../joint-four-site-swap-audit/README.md) and the [earlier full triple overlap model](../joint-all-triple-overlap-lift/README.md). The logged failure counts are rational evaluations of trial assignments. A simultaneous lift through all the stated constraints remains open.
