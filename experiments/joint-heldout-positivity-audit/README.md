# New split and reflection tests centered on the second sample

Start at 63ef19af0fc2a0f0753a85ce4be3c17f92dc095e. Reconstruct the exact 143,972-coordinate assignment from the two equation samples. For each copy class from three through six, choose the first 20 sorted terminal keys in the second sample that are outside the first sample and the 896 shared keys. Audit all their allowable vertex splits. Audit every reflection square and closure centered on a key present only in the second sample. Deduplicate exact split conditions against the original sampled and shared-center splits. Use exact values and outward width bounds on omitted split diagonals. Independently regenerate a raw certificate for the smallest failing condition in each applicable family. This audits the fixed assignment.

Seeds 113006 and 113007, one core, one numerical thread, 2 GiB and 290 seconds. No fitting.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=2147483648 python3 -B experiments/joint-heldout-positivity-audit/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-heldout-positivity.json

Archive exact diagnostics and raw certificates.
