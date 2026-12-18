# Joint lift through the supported three-site projections

Start at fb2c71116d7a788405af3de503ff69de42d78455. Fix the 896 shared moments and keep the full previously verified 144,214-coordinate model. Add the 1,980 projections from the common-site triple audit, using its 27,546 available triple occurrences. Use the previous buffered polygon and signed-sector fit, anchored on the projection coordinates. Add linear supports for failed projections with relative diagonal padding 1/25. Allow up to five 45-second LP calls within the wall budget. Verify any rational answer on all prior tests and independently rebuild the available triple overlaps with raw network reductions for exact projection replay. A numerical failure is inconclusive.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-three-site-star-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-three-site-lift.json /tmp/ame-three-site-lift.json.gz

Archive exact recovery or bounded diagnostics.

## Bounded outcome

The starting point reproduced the earlier 380 three-site projection failures and the same exact minimum slack. Two of the five LP calls produced rational assignments satisfying every earlier determinant, magnitude bound and sampled equation. These two assignments failed 110 and 45 of the stronger projections, respectively. The other three LP calls ended with at least one failed determinant after rational recovery. No joint witness was recovered. [Recovery diagnostics](result.json)

The run reuses Shub Ware's [two-site supporting inequalities](../six-copy-spectral-moments/README.md) and the [three-site audit](../joint-three-site-star-audit/README.md). The verified incumbent retains the earlier joint constraints. Feasibility with the stronger three-site projections remains open.
