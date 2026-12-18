# Joint lift through the coupled triple Gram tests

Start at a851f350f96ffa12ead2f21c722a8ad3db2fd637. Keep the 896 shared values fixed in the 144,214-moment model and use the latest verified point as the anchor. Include the coupled Gram for every one of the 180 cuts using all available triples. For a failing cut, use a rational quadratic trial vector to generate its linear support and cushion it by 1/8 of the diagonal. Retain the earlier split cushions and signed-sector buffer. Allow up to six 45-second LP calls within the wall budget. Recover rational moments and independently rebuild the raw triple overlaps for exact certification. Preserve the best replayed candidate. A numerical failure is inconclusive.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-disjoint-triple-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-disjoint-triple-lift.json /tmp/ame-disjoint-triple-lift.json.gz

Archive exact results and bounded diagnostics.

## Verified outcome

The best rational point passes 176 of the 180 coupled triple Gram tests. Four fail by exact inequalities, compared with 35 at the starting point. All 1,980 earlier common-site projections and all 180 two-site projections pass, as do the sampled equation, width, reflection, split and signed-sector checks. The point preserves all 896 shared values. Independent replay regenerates the raw triple overlaps and certifies every coupled comparison with rational quadratic bounds. [Exact candidate](assignment.json.gz) · [Replay and recovery counts](result.json)

The rational recoveries after calls one, two, three, four and six had 15, nine, six, four and five coupled violations. Call five failed one split determinant during rational recovery. The archive retains the candidate from call four. The fit uses the [coupled Gram audit](../joint-disjoint-triple-audit/README.md), based on Shub Ware's centered triple Gram, and reuses the [buffered projection fitter](../joint-three-site-buffered-lift/README.md). A simultaneous solution of all 180 coupled constraints and unrestricted AME(11,3) remain open.

The gzip uses the same sorted key order as the preceding buffered witness. Missing indices represent zero. Its SHA-256 is `b79dc29f1ada9d5a862bb80fbd372b8fbdce2fcbec926ffc37790633fe44bbe5`. Append `--verify` to the registered command and use the archived paths to replay without the LP.
