# Joint shared moment fit with all supported splits

Start at d5f71c56340d1e8e1fda2e01d71c1042ba2146ba. Release all 896 shared moments. Retain the previous supported joint model, four exact reflection projection cuts, width envelopes and two sampled affine identities. Generate all 126,422 shared-center split occurrences. Enforce all PSD split blocks fully supported on the 896 coordinates and each nonnegativity condition for an available split diagonal. Collapse duplicates for the solve, then regenerate the raw doubled networks and verify every supported determinant and available diagonal exactly. Reuse the unchanged Clarabel proposal and three archived rational rounding precisions. A numerical failure is inconclusive. Omitted moment completion and the two-site tests are outside this fit.

Seed 113006, one core, one thread, 2 GiB and 290 seconds including a single 95-second solve.

    PYTHONPATH=/tmp/ame-sdp-deps OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=2147483648 python3 -B experiments/joint-fourier-all-supported-splits/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-all-supported-splits.json

Archive the numerical outcomes and any independently verified rational point.
