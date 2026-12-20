# Guard every degree-four projection at the incumbent

Start at f0fdb7f880c67cb28abdf4d62fed3f53cf2aee62. Test whether seeding supports for all 180 degree-four Gram tests at the current rational incumbent allows improvement beyond its eight violations. Seed each passing test with a cushion equal to half its exact certified lower slack. Seed each failing test with positive padding equal to one quarter of its diagonal, with a minimum of 2^-80. Keep the same 144,293 coordinates, 896 fixed shared values, both equation samples and all positivity checks. Use the previous exact retraction on any recovered point that fails the coupled degree-three tests. Rank candidates first by failed or unclassified degree-four count and then by worst certified slack. Independently replay any strict improvement from raw networks. The Gram evaluator stays fixed.

Seeds 113006 and 113007, up to five 45-second LP calls, one core, one thread, 2 GiB and 295 seconds. If the fit reaches its wall limit before replay, check any checkpoint in a separate 190-second pass. Archive exact evidence or bounded diagnostics.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-four-site-full-guards/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /workspace/scratch/ame-four-site-full-guards/result.json /workspace/scratch/ame-four-site-full-guards/assignment.json.gz

## Verified outcome

The five certified degree-three trials left nine, nine, eight, eight and five degree-four violations. The fifth trial passed all coupled degree-three tests at full weight. The retained rational assignment passes 175 of 180 degree-four tests, with five exact violations and no unclassified cuts. Its worst certified degree-four slack rose from approximately `-2.10e-11` to `-6.39e-12`.

The raw-network replay preserves the 896 shared values, both 30,000-occurrence equation samples, the earlier split and reflection tests, 3,960 signed determinants, 180 degree-two projections, and 1,980 degree-three star projections. It also passes all 180 coupled degree-three projections, which include 29,700 triple overlap occurrences. The next feasibility question on this support is simultaneous satisfaction of the remaining five degree-four tests.

The fit starts from the [retracted rational assignment](../joint-four-site-retracted-fit/assignment.json.gz) and uses the exact trial bounds from the [degree-four Gram audit](../joint-four-site-swap-audit/README.md). Replay the [retained assignment](assignment.json.gz) against the [report](result.json) without the optimizer.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 190s prlimit --as=2147483648 python3 -B experiments/joint-four-site-full-guards/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths experiments/joint-four-site-full-guards/result.json experiments/joint-four-site-full-guards/assignment.json.gz --verify
