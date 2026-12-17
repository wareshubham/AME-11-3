# New split and reflection tests centered on the second sample

Start at 63ef19af0fc2a0f0753a85ce4be3c17f92dc095e. Reconstruct the exact 143,972-coordinate assignment from the two equation samples. For each copy class from three through six, choose the first 20 sorted terminal keys in the second sample that are outside the first sample and the 896 shared keys. Audit all their allowable vertex splits. Audit every reflection square and closure centered on a key present only in the second sample. Deduplicate exact split conditions against the original sampled and shared-center splits. Use exact values and outward width bounds on omitted split diagonals. Independently regenerate a raw certificate for the smallest failing condition in each applicable family. This audits the fixed assignment.

Seeds 113006 and 113007, one core, one numerical thread, 2 GiB and 290 seconds. No fitting.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=2147483648 python3 -B experiments/joint-heldout-positivity-audit/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-heldout-positivity.json

Archive exact diagnostics and raw certificates.

## Verified outcome

The second sample contributes 67,497 terminal keys outside the original row sample and the shared keys. The initial center-count assertion required 20 keys in each class. There are no eligible three-copy keys, so the replay uses the first 20 in each of the four-, five-, and six-copy classes.

The audit found 3,055 distinct new split tests, including 2,715 with both diagonals specified by the witness. Of those, 222 fail. A further 50 tests with missing diagonals fail by a known negative diagonal or an outward determinant bound. The reflection audit found 23 negative squares among 80 and 55 failed closures among 126. [Exact counts and raw certificates](result.json)

For example, the four-copy key $(4,(0,0,0,0,1,6,9,9,9,9,23))$ has a reflection closure to the normalized constant with five splices and six identity pairs. It requires its moment to be at least $3^{-16}$. The archived value falls below that bound by exactly $217743437500003/43046721000000000000000$. The raw network independently reproduces the reflection cut and closure exponents. This condition rules out the fixed assignment even if each missing coordinate is allowed to vary.

The new tests reuse Shub Ware's [split networks](../six-copy-split-cones/README.md) and [reflection closure construction](../six-copy-reflection/README.md). The registered command replays the exact audit with the available centers. Feasibility with free omitted moments and unrestricted AME(11,3) remains open.
