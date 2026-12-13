# Joint positivity on the complete sampled affine projection

Start at 8e0069dc055e853db02d5cb68363a4cae9be0b8e. Use the 896-coordinate Fourier, erasure and PPT model with both exact sampled affine identities and the 146 retained outward projection inequalities. Eliminate two coordinates by rational substitution before fitting. Keep width bounds for all reconstructed coordinates. All other moments may vary.

Use one Clarabel 0.11.1 proposal, then verify any recovered assignment through the full raw Fourier, PPT and spectral replay, the projected inequalities and the exact source rows of both affine identities. If these checks pass, try the existing bounded common-equation LP to lift that exact point through all 30,000 sampled equations within the width bounds. Save a rational completion or a replayable separator if recovered. A failed sufficient fit or numerical result alone is inconclusive. Split and swap Grams on omitted coordinates remain outside this run.

Use seed 113006, one core and one numerical thread, 1 GiB and 280 seconds. Build the usual width helper. From repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 280s prlimit --as=1073741824 python3 -B experiments/joint-fourier-affine-completion/run.py /tmp/ame-two-lift-widths /tmp/ame-fourier-affine.json /tmp/ame-fourier-affine.json.gz

Archive the reduced assignment, exact replays and any full width-bounded lift.
