# Exact affine projection of the sampled equations

At c22d495ec122b5da022a66c096d48fcbb74bd640, eliminate the omitted coordinates before the 896 retained Fourier, erasure and PPT coordinates, using all 30,000 sampled rows at seed 113006. Compute the entire rational affine equality basis on the retained coordinates. Individual radius projections can miss equalities formed by canceling shared omitted moments.

Use sparse rational elimination and track original row combinations. Independently replay each retained basis relation by summing its original rows, and verify an elimination rank decomposition with a separate finite-field rank check. Check that the previously published 77-row identity and row 327 reduce to zero in the new basis. Count which projected equalities the archived witness violates. Width bounds and positive Gram tests are outside this equality projection.

One process, one numeric thread, 1 GiB, 240 seconds. From the root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B experiments/joint-fourier-exact-row-projection/run.py /tmp/ame-exact-row-projection.json

Archive the exact basis, source combinations and replay counts.

## Verified outcome

The exact ranks are 4,357 for the full sampled row space and 4,355 for its projection onto the omitted columns. The kernel therefore has dimension two. Its two independent rows give every affine equality from the sample on the 896 retained moments. The ranks were independently reproduced modulo 1,000,003 with reverse row and pivot order. Source combinations verify both identities directly. [Exact basis](result.json)

The first basis relation is row 327 divided by 354294, and the archived projected witness satisfies it. The second is the sum of rows 4838 and 12240 divided by 236196. Its residual is -1674047/944784000000. It contains nine retained moments and a constant. This two-row certificate implies the same obstruction as the earlier 77-row separator after accounting for the first basis relation. Both source combinations were independently reconstructed from raw signed permutations.

The sparse elimination and finite-field audit reuse the frozen sampler from Shub Ware's [six-copy contraction experiment](../six-copy-contractions-2026-12-08/README.md). Run with --verify and the published report path to regenerate the ranks and certificates. Satisfying both identities suffices for an algebraic completion to the sampled equations. A completion within the width and positivity constraints is a separate condition and remains open.
