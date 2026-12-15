# Joint shared moment fit with all supported splits

Start at d5f71c56340d1e8e1fda2e01d71c1042ba2146ba. Release all 896 shared moments. Retain the previous supported joint model, four exact reflection projection cuts, width envelopes and two sampled affine identities. Generate all 126,422 shared-center split occurrences. Enforce all PSD split blocks fully supported on the 896 coordinates and each nonnegativity condition for an available split diagonal. Collapse duplicates for the solve, then regenerate the raw doubled networks and verify every supported determinant and available diagonal exactly. Reuse the unchanged Clarabel proposal and three archived rational rounding precisions. A numerical failure is inconclusive. Omitted moment completion and the two-site tests are outside this fit.

Seed 113006, one core, one thread, 2 GiB and 290 seconds including a single 95-second solve.

    PYTHONPATH=/tmp/ame-sdp-deps OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=2147483648 python3 -B experiments/joint-fourier-all-supported-splits/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-all-supported-splits.json

Archive the numerical outcomes and any independently verified rational point.

## Verified outcome

A new exact rational point on 896 coordinates passes all 96,424 fully specified split Gram occurrences and all 222,401 diagonal sign occurrences with available coordinates. The independent replay uses the raw doubled networks for the full 126,422-occurrence enumeration and checks the original inequalities exactly. The fitted model retains 2,166 distinct supported center and diagonal triples and 53 available nonconstant diagonal keys. The new point satisfies the two-moment inequality that excluded the previous witness. [Exact witness and replay counts](result.json)

The same point satisfies the two affine identities, the 146 earlier projected inequalities, all four normalized reflection cuts, all 896 magnitude bounds, the Fourier, erasure and PPT checks, and the previously supported sampled positivity checks. The first rational reconstruction passed all exact tests. The search reuses the [joint four-cut solver](../joint-reflection-cuts-feasibility/README.md) and Shub Ware's [doubled network construction and independent replay](../six-copy-split-cones/README.md).

For optimizer-free verification, append `--verify` to the registered command and substitute the archived result path. Extending the new shared values through split blocks that use omitted moments and through the prior two-site constraints remains open. The unrestricted AME(11,3) existence question remains open.
