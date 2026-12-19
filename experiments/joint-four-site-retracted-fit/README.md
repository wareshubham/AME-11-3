# Exact retraction during the degree-four fit

Start at 79e0e4e584ab9c96ff52a0bcfc0f41e68e37b525. Test whether keeping a verified incumbent between LP calls reduces the 30 degree-four violations. Keep the current 144,293 coordinate support, 896 shared values, equations, positivity tests and evaluator. Use the archived rational incumbent as the starting point and as the first anchor. Accumulate the degree-four and degree-three supports from the recovered points. When a recovered point fails the coupled degree-three tests, bracket the passing portion of the segment from the current incumbent by four exact dyadic bisections. Test the largest certified passing endpoint. Move the LP anchor only on strict improvement in the number of failed or unclassified degree-four tests, breaking ties by minimum certified degree-four slack. Independently replay a retained assignment on raw networks.

Seeds 113006 and 113007, at most five 45-second LP calls, one core, one thread, 2 GiB and 295 seconds. The run saves its report and assignment after each improvement. A separate raw replay has the same resources and a 190-second wall limit. Archive bounded diagnostics, interruption or exact replay.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-four-site-retracted-fit/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /workspace/scratch/ame-four-site-retracted/result.json /workspace/scratch/ame-four-site-retracted/assignment.json.gz

## Verified outcome

The first three calls improved the degree-four failure count from 30 to 23, 11 and eight. The first and third improvements used weights 1/2 and 9/16, respectively. The fourth call also left eight violations with a lower minimum certified slack. The fifth left nine. The retained assignment therefore comes from the third call. Its assignment satisfies 172 of the 180 degree-four tests, with eight certified violations and no unclassified cuts.

The raw replay preserves the 896 shared values, both 30,000-occurrence equation samples, all previous split and reflection checks, 3,960 signed determinants, 180 degree-two projections, 1,980 degree-three star projections, and the 180 coupled degree-three projections across all 29,700 triple overlaps. The simultaneous lift through the remaining eight degree-four tests remains open at this support and choice of fixed values.

This experiment starts from the [guarded rational assignment](../joint-four-site-guarded-refinement/assignment.json.gz) and reuses the test from the [degree-four Gram audit](../joint-four-site-swap-audit/README.md). The [exact replay report](result.json) and [retained assignment](assignment.json.gz) allow verification without the optimizer.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 190s prlimit --as=2147483648 python3 -B experiments/joint-four-site-retracted-fit/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths experiments/joint-four-site-retracted-fit/result.json experiments/joint-four-site-retracted-fit/assignment.json.gz --verify
