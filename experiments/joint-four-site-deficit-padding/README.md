# Scale degree-four padding by the remaining deficit

Start at e18067dfd87cf5970a2dad5903e3826395d61285. Test whether exact deficit-scaled padding improves the incumbent with five remaining violations. Seed all 180 degree-four supports at the incumbent. For failing or unclassified tests, cap the added padding at half the magnitude of the certified lower gap, subject to the 2^-80 floor, instead of using the full quarter-diagonal padding. Apply the same rule to the adaptive degree-four supports. Preserve existing lower-degree supports, rational retraction, 144,293 coordinates, 896 fixed values, equation samples, positivity checks and evaluator. Retain a strict improvement by degree-four failure or unclassified count, then worst certified slack. Replay any retention on raw networks.

Seeds 113006 and 113007, five 45-second LP calls at most, one core, one thread, 2 GiB and 295 seconds. Allow separate optimizer-free replay of the checkpoint for 190 seconds. Archive exact evidence or bounded diagnostics.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-four-site-deficit-padding/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /workspace/scratch/ame-four-site-deficit-padding/result.json /workspace/scratch/ame-four-site-deficit-padding/assignment.json.gz

## Verified outcome

The first fit did not recover exactly and added a cushion for one failing determinant. Calls two through five left five, four, five and four degree-four violations while passing all coupled degree-three tests. The fifth point was retained because it had the better worst slack of the two four-violation candidates. The archived rational assignment passes 176 of 180 supported degree-four tests, with four exact violations and no unclassified comparisons. Its worst certified degree-four slack rose from approximately `-6.39e-12` to `-9.02e-14`.

The raw-network replay preserves the 896 shared values, both 30,000-occurrence equation samples, the split and reflection checks, 3,960 signed determinants, 180 degree-two projections, 1,980 degree-three star projections, and all 180 coupled degree-three projections with 29,700 occurrences. Simultaneous degree-four feasibility at this support remains open.

The fit starts from the [full-guard incumbent](../joint-four-site-full-guards/assignment.json.gz) and uses the [degree-four Gram audit](../joint-four-site-swap-audit/README.md). The [replay report](result.json) and the [rational assignment](assignment.json.gz) can be checked without the optimizer.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 190s prlimit --as=2147483648 python3 -B experiments/joint-four-site-deficit-padding/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths experiments/joint-four-site-deficit-padding/result.json experiments/joint-four-site-deficit-padding/assignment.json.gz --verify
