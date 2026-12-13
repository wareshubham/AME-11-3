# Joint positivity on the complete sampled affine projection

Start at 8e0069dc055e853db02d5cb68363a4cae9be0b8e. Use the 896-coordinate Fourier, erasure and PPT model with both exact sampled affine identities and the 146 retained outward projection inequalities. Eliminate two coordinates by rational substitution before fitting. Keep width bounds for all reconstructed coordinates. All other moments may vary.

Use one Clarabel 0.11.1 proposal, then verify any recovered assignment through the full raw Fourier, PPT and spectral replay, the projected inequalities and the exact source rows of both affine identities. If these checks pass, try the existing bounded common-equation LP to lift that exact point through all 30,000 sampled equations within the width bounds. Save a rational completion or a replayable separator if recovered. A failed sufficient fit or numerical result alone is inconclusive. Split and swap Grams on omitted coordinates remain outside this run.

Use seed 113006, one core and one numerical thread, 1 GiB and 280 seconds. Build the usual width helper. From repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 280s prlimit --as=1073741824 python3 -B experiments/joint-fourier-affine-completion/run.py /tmp/ame-two-lift-widths /tmp/ame-fourier-affine.json /tmp/ame-fourier-affine.json.gz

Archive the reduced assignment, exact replays and any full width-bounded lift.

## Verified outcome

A single rational assignment on 64,717 coordinates satisfies all 30,000 sampled equations and width bounds. Its restriction to 896 coordinates satisfies both exact affine identities, all 146 retained projected inequalities, all 2,048 shared Fourier blocks, both erasure Grams, and all 303 three-copy positivity blocks. Each rational reconstruction passed on its first attempt. [Exact report and 896 moments](result.json) · [Full assignment](assignment.json.gz)

The separate replay independently reduces the three signed raw source rows of the two identities. It regenerates the 2,864 relevant projected row bounds and checks the original Fourier, spectral and PPT forms. It then substitutes the gzip assignment into every sampled row and checks every squared radius. The omitted-coordinate equations have rank 4,355, in agreement with the preceding [affine projection](../joint-fourier-exact-row-projection/README.md).

The fit reuses the [free joint model](../joint-free-fourier-erasure-ppt/README.md), Shub Ware's [shared Fourier construction](../four-copy-shared-boundary/README.md), and the [common-equation solver](../free-erasure-common-equations/README.md). The gzip indices use the sorted union of nonconstant sampled row keys and the 896 reduced model keys. Omitted indices represent zero. Its SHA-256 is ff20daf69ea538ac8665fc08fead50bce396d9a97f12e82b25fa050d6308df1a. Run with --verify and the published report and assignment paths for an optimizer-free replay. Reflection, swap and two-site constraints on this same extension and pure-state realization remain open.
