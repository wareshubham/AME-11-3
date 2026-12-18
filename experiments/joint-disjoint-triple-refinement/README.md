# Refinement of the four remaining coupled triple tests

Start at f9a266f8d1d33247457b79a6064ffdcd9ce0afc5 and use its 176-of-180 rational candidate as the first anchor. Preserve all 896 shared values and the same 144,214-coordinate model. Seed known split cushions from the previous runs. Add supports for failed or unresolved coupled tests with padding 1/4 of the diagonal. Guard certified passing cuts whose slack lies below 1/128 of their diagonal using supports padded by at most half their slack. Reuse the buffered LP and rational recovery. Preserve the best candidate passing the earlier checks and independently replay all coupled cuts from the raw networks.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds. At most six 45-second LP calls within the wall budget. Numerical failure is inconclusive.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-disjoint-triple-refinement/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-disjoint-refinement.json /tmp/ame-disjoint-refinement.json.gz

Archive exact recovery and replay or bounded diagnostics.

## Verified outcome

The fourth rational recovery passes all 180 coupled triple Gram tests with a strictly positive certified minimum slack. The replay uses the 27,546 available triple overlaps. All 1,980 common-site and 180 two-site projections also pass, together with both equation samples, widths, all earlier split and reflection checks, and the signed-sector determinants. The 144,214-coordinate assignment preserves all 896 shared moments. [Exact assignment](assignment.json.gz) · [Replay and recovery counts](result.json)

The recovery sequence had four, four, six and zero coupled violations. The search uses nine previously identified split cushions and guards near-boundary coupled projections. The exact replay regenerates the triple networks and bounds the original Schur complements by rational arithmetic. This uses the [preceding joint lift](../joint-disjoint-triple-lift/README.md) and Shub Ware's [coupled triple Gram](../../proofs/two-site-centered-boundary.md#three-site-extension).

The gzip uses the same sorted key order as the preceding assignment. Missing indices are zero. Its SHA-256 is `0420c189a045a1b6fa0517f75942f051456e60dbd68c1cba80be6e489ee4d590`. Append `--verify` to the registered command and use the archived paths for optimizer-free replay. Extending the test to the omitted triple overlaps and realizing the moments by a single pure AME(11,3) state remain open.
