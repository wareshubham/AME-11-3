# Scale degree-four padding by the remaining deficit

Start at e18067dfd87cf5970a2dad5903e3826395d61285. Test whether exact deficit-scaled padding improves the incumbent with five remaining violations. Seed all 180 degree-four supports at the incumbent. For failing or unclassified tests, cap the added padding at half the magnitude of the certified lower gap, subject to the 2^-80 floor, instead of using the full quarter-diagonal padding. Apply the same rule to the adaptive degree-four supports. Preserve existing lower-degree supports, rational retraction, 144,293 coordinates, 896 fixed values, equation samples, positivity checks and evaluator. Retain a strict improvement by degree-four failure or unclassified count, then worst certified slack. Replay any retention on raw networks.

Seeds 113006 and 113007, five 45-second LP calls at most, one core, one thread, 2 GiB and 295 seconds. Allow separate optimizer-free replay of the checkpoint for 190 seconds. Archive exact evidence or bounded diagnostics.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-four-site-deficit-padding/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /workspace/scratch/ame-four-site-deficit-padding/result.json /workspace/scratch/ame-four-site-deficit-padding/assignment.json.gz
