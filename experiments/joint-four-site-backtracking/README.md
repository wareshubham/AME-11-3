# Backtrack degree-four trials that stall

Start at 4c49d257a19b64ce6036ab782066249835265353. Test whether exact backtracking can resolve the four remaining supported degree-four violations. Keep the deficit-scaled supports, lower-degree retraction, 144,293 coordinates, 896 fixed values, equation samples, positivity checks and evaluator. If a trial after lower-degree retraction fails to improve the degree-four count and worst-slack ranking, check its exact half-step and quarter-step from the verified incumbent. Accept the first strict improvement that passes the earlier projection tests. Independently replay a retained assignment on raw networks.

Seeds 113006 and 113007, at most five 45-second LP calls, one core, one thread, 2 GiB and 295 seconds. Verify a retained checkpoint separately without the optimizer for up to 190 seconds if required. Archive exact evidence or bounded diagnostics.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-four-site-backtracking/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /workspace/scratch/ame-four-site-backtracking/result.json /workspace/scratch/ame-four-site-backtracking/assignment.json.gz

## Verified outcome

The second LP call produced an exact rational assignment that passes all 180 supported degree-four Gram tests. It took the full step, so this result does not isolate a benefit from backtracking. The minimum certified degree-four slack is positive, approximately `3.57e-14`. The degree-four projections use all overlaps through degree three and 53,535 of the 59,400 degree-four overlap occurrences.

Raw-network replay preserves the 896 shared values, both 30,000-occurrence equation samples, the earlier split and reflection tests, 3,960 signed determinants, 180 degree-two projections, 1,980 degree-three star projections and all 180 coupled degree-three projections. This establishes feasibility for the supported moment tests. The 5,865 omitted degree-four occurrences and the unrestricted state-existence question remain open.

The initial launch hit the 2 GiB address-space cap while constructing the LP equality matrix before the first solve. The rerun removed a redundant import of the previous runner and kept the registered search, evaluator and resource limits. The startup report records the interrupted launch.

The fit uses the [deficit-padding incumbent](../joint-four-site-deficit-padding/assignment.json.gz) and the [degree-four Gram audit](../joint-four-site-swap-audit/README.md). The [replay report](result.json) and [rational assignment](assignment.json.gz) can be checked without the optimizer.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 190s prlimit --as=2147483648 python3 -B experiments/joint-four-site-backtracking/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths experiments/joint-four-site-backtracking/result.json experiments/joint-four-site-backtracking/assignment.json.gz --verify
