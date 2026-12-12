# Full sampled equation lift of the projected 896-moment witness

Start at 009db094e6ed3a3a79f973554010b822d5a689c5. Pin its 896 verified joint moments. Use the frozen seed 113006 and all 30,000 sampled equations. Seek one rational assignment to the omitted coordinates within the individual width radii. Use the archived common-equation solver, with its inward-radius LP proposal and exact sparse reconstruction. If a candidate fails, test a rational row-combination separator against the exact outward width bounds. A numerical result alone is inconclusive.

One core and numerical thread, 1 GiB, 220 seconds, no added seed. Build the width helper as in the preceding experiments. From repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 220s prlimit --as=1073741824 python3 -B experiments/joint-fourier-projected-witness-lift/run.py /tmp/ame-two-lift-widths /tmp/ame-joint-projected-lift.json /tmp/ame-joint-projected-lift.json.gz

Replay any completion by exact row substitution and squared width checks with the pinned values preserved. Replay any separator using the signed row and vertex-order checks. The split, swap and two-site lift remains outside this experiment.
