# Common sampled equations and pinned-center split Grams

Start at f4d11d5b5f38012412b26cdcdc75e2aa41ddf4a9. Freeze the 123 joint erasure–PPT moments. Seek one shared completion for all 30,000 sampled six-copy equations and the 34,435 split Grams centered on those pins, with every terminal within its magnitude bound. Reuse seed 113006 and the frozen reduction and split diagrams.

For each split with one free diagonal, impose the exact lower bound obtained from the pinned center and other diagonal. When both diagonals are free, compute conservative lower bounds by scaling both inward width radii by the smallest common multiple of 1/1024 that makes the determinant nonnegative. Aggregate these lower bounds by terminal. This sufficient box makes the first fit linear. If needed try the archived rational polygon fit, preserving the same pins and exact replay. Verify every sampled equation, bound and original split determinant by exact substitution. Independently rebuild all doubled networks using the reverse explicit matching. A failed sufficient LP gives no exact obstruction.

Use one core and numerical thread, at most two 45-second LPs, 1 GiB and 240 seconds total. Build widths.cpp as in the previous experiment. From the repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B experiments/joint-ppt-equations-splits/run.py /tmp/ame-two-lift-widths /tmp/ame-ppt-splits.json /tmp/ame-ppt-splits.json.gz

Archive the exact checks and any rational witness. The older sampled-center, signed-sector, projection and Fourier tests are outside this lift.

## Verified outcome

One rational assignment on 64,645 coordinates preserves all 123 erasure–PPT moments, satisfies all 30,000 sampled equations, and passes all 34,435 pinned-center split Grams and all individual magnitude bounds. The sufficient box reported numerical infeasibility. The sufficient polygon recovered an exact point on its first active-set attempt. The independent replay rebuilt both doubled networks using raw vertex labels and checked the original determinants without the polygon approximation. [Exact witness](assignment.json.gz) · [Fit and replay counts](result.json)

The solver and raw replay reuse Shub Ware's [split-cone experiment](../six-copy-split-cones/README.md) and the common [sampled-equation method](../free-erasure-common-equations/README.md). This joins the two previously separate completions of this fixed section. Compatibility with the older sampled-center, signed-sector, projection and Fourier constraints on one common extension remains open.

Gzip indices follow the sorted union of nonconstant sampled row keys, pinned keys, and doubled diagonal keys. Omitted indices are zero. The SHA-256 is 26a493252380372ddd88c85d959e555be26de3d1f1e73d9820b5d15977f66223. To replay without optimization, append --verify and use the published report and assignment paths.
