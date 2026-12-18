# Cushioned recovery of the three-site projection lift

Start at e228368db873a03dbf9d16d4ffdc165b95696b13. Keep all 896 shared values fixed and enforce the same 144,214-coordinate model and 1,980 three-site projections. Seed the polygon with the cushioned supports from the split determinants that failed in the last three-site search and the preceding held-out positivity run. Use relative padding 1/8 on failed three-site projections and keep the scaled L1 anchor on the last exact iterate. Allow up to six 45-second LP calls within the wall budget. Preserve the best exactly recovered candidate and independently replay all earlier tests and the known triple projections before claiming a joint witness. Numerical failure is inconclusive.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-three-site-buffered-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-three-site-buffered.json /tmp/ame-three-site-buffered.json.gz

Archive exact replay or bounded diagnostics.

## Verified outcome

One rational point on 144,214 coordinates preserves all 896 shared values and passes all 1,980 supported three-site projections with positive minimum slack. The same point passes both equation samples, all magnitude bounds, both sampled reflection families, the 126,422 shared-center splits, 3,960 signed-sector determinants and 180 two-site projections. The triple replay rebuilds the overlap networks independently. [Exact assignment](assignment.json.gz) · [Recovery diagnostics and replay counts](result.json)

The initial fit cushioned six previously troublesome split cones. Four LP calls yielded candidates passing the earlier exact checks, with three-site failure counts of 96, 56, 10 and 0. The other two calls still had a split determinant failure after rational recovery. The final candidate uses only the triples present in the joint model. The projection constraints reuse Shub Ware's [two-site supports](../six-copy-spectral-moments/README.md) and the [three-site audit](../joint-three-site-star-audit/README.md).

The gzip uses the same sorted key order as the earlier [held-out positivity lift](../joint-heldout-positivity-lift/README.md). Missing indices are zero. The SHA-256 is `a968c5096a31a1f978ba73017b504e9d18266255a80f08df3409b681309fa8dd`. Append `--verify` to the registered command and use the archived assignment and report paths for an optimizer-free replay. Pure-state realization and unrestricted AME(11,3) remain open.
