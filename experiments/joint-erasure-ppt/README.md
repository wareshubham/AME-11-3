# Free erasure moments with three-copy positivity

Start at 4ab5e353c4d9d77ddecc236156e461823152808e. Its separator excludes all completions of the six archived third moments. Release all six and all other nonconstant entries. Combine the 105-coordinate nested spectral and erasure model with all original and transposed three-copy positivity blocks on the same contraction keys. Impose the existing contraction-width bounds on the union. Keep both erasure Grams, the earlier spectral blocks, the cubic-quartic full-support conditions and the exact fractional-mass bounds.

Use Clarabel 0.11.1 and the existing normalized affine Gram fitter for one numerical proposal. Recover either a rational common assignment or a rational positive sum of Gram tests with a strictly negative exact radius envelope. Verify positive proposals via separate exact principal-minor and characteristic-polynomial checks, including the raw projector probabilities. Use a solver-free archive replay. A numerical result has no proof status. Scope is the joint finite spectral and PPT model, with the full sampled contraction lift and the shared four-copy boundary reserved for later.

No additional random seed. Use one CPU core, one numerical thread, 1 GiB memory and 240 seconds wall time. From the root, build the width helper as in the [free-erasure experiment](../free-erasure-grams/README.md). Then run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B experiments/joint-erasure-ppt/run.py /tmp/ame-free-erasure-widths /tmp/ame-joint-erasure-ppt.json

Archive the result and exact certificate.
