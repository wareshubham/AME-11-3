# Shared moment feasibility with four normalized reflection cuts

Start at ef65f2527e97aff71e5264cbe83f58a46b214cc7. Release all 896 nonconstant moment values in the exact supported joint model of 7676ba4. Impose all four exact width-free normalized reflection cuts of ef65f25 alongside the previous affine equalities, width envelopes, full Fourier and PPT blocks, erasure constraints, and all fully supported sampled reflection and signed-sector tests. Propose one solution using the unchanged Clarabel setup (95 solver seconds) and the previous three rational rounding precisions. Replay all previous exact tests and recompute the four cuts with the independent raw networks. A failed solve is inconclusive.

Seed 113006 for sampled networks, one core, one thread, 2 GiB and 290 seconds for the search. Use the previous mirror and width helper binaries and the installed Clarabel package.

    PYTHONPATH=/tmp/ame-sdp-deps OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=2147483648 python3 -B experiments/joint-reflection-cuts-feasibility/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-reflection-cuts-feasibility.json

Archive exact witness or bounded outcome as result.json. Full sampled reflection and two-site completion are outside this experiment.

## Verified outcome

A rational assignment on all 896 coordinates satisfies the four normalized reflection cuts, with strict slack in each. It also satisfies both exact affine identities, all 146 earlier projected inequalities, all 896 width bounds, 2,048 Fourier blocks, 303 original and partially transposed three-copy positivity blocks, and 139 erasure principal minors. The independent sampled replay verifies 1,897 split Grams, 32 reflection squares, 42 closures and 2,272 signed-sector determinants on the supported coordinates. [Exact assignment and replay counts](result.json)

The numerical solver proposed the point. Exact substitution and the archived raw network reducers certify all listed tests. The raw reductions and normalizations are those of the [supported joint model](../joint-fourier-fixed-support-positivity/README.md) and [normalized closure projection](../joint-normalized-closure-projection/README.md). Append --verify and substitute the archived result.json path for the output path to replay independently from the assignment.

A common lift through the full sampled equations and reflection constraints involving omitted moments remains open. Satisfying these four necessary inequalities leaves the unrestricted AME(11,3) question open.
