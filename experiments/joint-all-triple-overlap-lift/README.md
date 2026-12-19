# Joint lift through all triple overlaps

Start at a14be8915206b19ae5fe699c6d96925fb07a3201. Introduce every missing triple overlap needed by the 180 coupled Gram tests. Audit the zero-filled incumbent, then hold only the 896 shared values fixed during any fit. Retain both equation samples and all prior positivity tests. Reuse the buffered fit, including its split cushions, signed-sector support and guarded coupled projection cuts. Allow up to six 45-second calls inside the wall limit. Independently rebuild every triple overlap and replay the exact coupled inequalities, bounds and prior tests. Numerical failure is inconclusive.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-all-triple-overlap-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-all-triple-lift.json /tmp/ame-all-triple-lift.json.gz

Archive exact outcome and bounded diagnostics.

## Verified outcome

The lift adds 79 distinct overlap coordinates and tests all 29,700 triple occurrences across the 180 coupled Gram matrices. One exact rational assignment on 144,293 coordinates passes every coupled test with positive certified minimum slack. It preserves all 896 shared values and passes both equation samples, the earlier split, reflection, signed-sector and projection tests, and all width bounds. [Exact assignment](assignment.json.gz) · [Exact replay and recovery counts](result.json)

Filling the new coordinates with zero at the preceding point produced eleven coupled violations. The five rational recoveries passing the earlier checks had nine, seven, seven, four and zero coupled violations. The fifth LP call had a split determinant failure after recovery. The initial replay stopped at the inherited common-site overlap count because it received the enlarged key set. The corrected replay uses the original support for those legacy projections and the enlarged support for the new coupled tests. The replay regenerates the full triple overlaps through the independent raw reducer. [Preceding coupled refinement](../joint-disjoint-triple-refinement/README.md) · [Shub Ware's triple Gram](../../proofs/two-site-centered-boundary.md#three-site-extension)

The gzip is indexed by the sorted union of the preceding keys and the added nonconstant triple keys. Missing indices represent zero. The SHA-256 is `cbcf6b927cfbe45af372ed5c5acf6170b53f6e4bd3ef6e3601475437daf88042`. Append `--verify` to the registered command and use the archived paths for optimizer-free replay. Realization by a single pure AME(11,3) state remains open.
