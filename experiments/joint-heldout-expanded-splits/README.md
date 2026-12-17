# Combined equations through the expanded split and reflection tests

Start at 0886b400fac28cf59a3bcce6417103a6f2f6f9e2. Preserve the 896 shared Fourier, erasure and PPT values. Impose both 30,000-occurrence equation samples and all width bounds, plus the ordinary sampled split and reflection tests of the original seed and the 126,422 shared-center splits. Reuse the buffered sampled polygon, expanded split box and equation-only rational recovery of a66a9d9. Allow one 45-second LP. Replay all original tests and both equation samples exactly, including independent raw checks of the published held-out counterexamples. Signed sectors, two-site projections, and reflection tests newly centered on the second sample are outside this experiment.

Seeds 113006 and 113007, one core, one numerical thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-heldout-expanded-splits/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-heldout-expanded.json /tmp/ame-heldout-expanded.json.gz

Archive exact recovery and replay counts, or bounded diagnostics. Numerical failures are inconclusive.

## Verified outcome

A rational assignment on 143,899 coordinates preserves all 896 shared values and satisfies both samples' 60,000 equation occurrences and all magnitude bounds. The same assignment passes 126,422 shared-center splits, 18,960 ordinary sampled split Grams, 284 reflection square signs and 445 closures. The two previously published held-out counterexamples have zero residual when independently reconstructed from raw networks. The replay also checks the nine input widths of those two equations by subset dynamic programming. [Exact assignment](assignment.json.gz) · [Replay and recovery counts](result.json)

The first rational reconstruction passed all tests. The fit reuses Shub Ware's [sampled split construction](../six-copy-split-cones/README.md), the [buffered expanded recovery](../joint-expanded-split-buffered-recovery/README.md), and the [combined width replay](../joint-heldout-width-lift/README.md).

The gzip indices follow the sorted union of shared, split and reflection keys and the nonconstant keys of both sampled equation sets. Missing indices are zero. Its SHA-256 is `9a9e954979ac9e26e29c6a246813944bed8d981ba9af5c9a664b1b318fa49f04`. Append `--verify` to the registered command and use the published paths to replay without the optimizer. Compatibility with the signed-sector and two-site conditions and unrestricted AME(11,3) remain open.
