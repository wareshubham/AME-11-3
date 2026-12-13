# Exact affine projection of the sampled equations

At c22d495ec122b5da022a66c096d48fcbb74bd640, eliminate the omitted coordinates before the 896 retained Fourier, erasure and PPT coordinates, using all 30,000 sampled rows at seed 113006. Compute the entire rational affine equality basis on the retained coordinates. Individual radius projections can miss equalities formed by canceling shared omitted moments.

Use sparse rational elimination and track original row combinations. Independently replay each retained basis relation by summing its original rows, and verify an elimination rank decomposition with a separate finite-field rank check. Check that the previously published 77-row identity and row 327 reduce to zero in the new basis. Count which projected equalities the archived witness violates. Width bounds and positive Gram tests are outside this equality projection.

One process, one numeric thread, 1 GiB, 240 seconds. From the root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B experiments/joint-fourier-exact-row-projection/run.py /tmp/ame-exact-row-projection.json

Archive the exact basis, source combinations and replay counts.
