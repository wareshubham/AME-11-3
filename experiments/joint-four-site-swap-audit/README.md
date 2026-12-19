# Degree-four swap Gram audit

Start at 0f059bd505e1ee5afa2995133cf2ad13bd69e0fc. Rebuild the 144,293-moment witness and the 180 archived swap cuts. Use every overlap through degree three and every available degree-four overlap. Form the uncentered swap Gram with entries given by the purity of the smaller side of the symmetric difference. Verify its eigenvalue lower bound from the exact Walsh spectrum and antipodal symmetry. Use a numerical solve only to propose a rational quadratic trial vector, then certify each comparison with exact bounds. Independently rebuild raw overlaps and a negative quadratic form for a failing cut if present. No moment fitting.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-four-site-swap-audit/run.py /tmp/ame-two-lift-mirrors /tmp/ame-four-site-audit.json

Archive exact diagnostics and a replayable certificate. An exclusion applies to the fixed assignment.
