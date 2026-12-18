# Coupled Gram audit of all available triples

Start at f6b959a1cbaf48b988737287429eaf9257045dc1. For each of the 180 swap cuts, use all available triple overlaps together. Use the centered triple Gram with diagonal 512/729 and disjoint entries 2/729 from proofs/two-site-centered-boundary.md. A numerical solve proposes a vector only. Rational quadratic evaluation and the row-sum lower eigenvalue bound certify each comparison or leave it unclassified. Independently rebuild the raw swap networks and verify an uncentered quadratic certificate for one failing cut. The test fixes the archived assignment.

Seeds 113006 and 113007, one core, one numerical thread, 2 GiB and 290 seconds. No moment fitting.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=2147483648 python3 -B experiments/joint-disjoint-triple-audit/run.py /tmp/ame-two-lift-mirrors /tmp/ame-disjoint-triple.json

Archive exact counts and evidence.
