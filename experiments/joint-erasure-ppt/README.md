# Free erasure moments with three-copy positivity

Start at 4ab5e353c4d9d77ddecc236156e461823152808e. Its separator excludes all completions of the six archived third moments. Release all six and all other nonconstant entries. Combine the 105-coordinate nested spectral and erasure model with all original and transposed three-copy positivity blocks on the same contraction keys. Impose the existing contraction-width bounds on the union. Keep both erasure Grams, the earlier spectral blocks, the cubic-quartic full-support conditions and the exact fractional-mass bounds.

Use Clarabel 0.11.1 and the existing normalized affine Gram fitter for one numerical proposal. Recover either a rational common assignment or a rational positive sum of Gram tests with a strictly negative exact radius envelope. Verify positive proposals via separate exact principal-minor and characteristic-polynomial checks, including the raw projector probabilities. Use a solver-free archive replay. A numerical result has no proof status. Scope is the joint finite spectral and PPT model, with the full sampled contraction lift and the shared four-copy boundary reserved for later.

No additional random seed. Use one CPU core, one numerical thread, 1 GiB memory and 240 seconds wall time. From the root, build the width helper as in the [free-erasure experiment](../free-erasure-grams/README.md). Then run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B experiments/joint-erasure-ppt/run.py /tmp/ame-free-erasure-widths /tmp/ame-joint-erasure-ppt.json

Archive the result and exact certificate.

## Verified outcome

One common rational assignment satisfies both models with all nonconstant entries free. It has 123 keyed coordinates, including all 24 third moments. The first rational reconstruction passes every proposed block. The solver-free replay checked all 360 earlier spectral blocks, 123 width bounds, 139 erasure principal minors, five full-support inequalities and 36 fractional-mass bounds. It separately verified all 1,241 principal minors of the 303 three-copy blocks, the affine factorization equations, and the 12 projector probabilities directly from permutations. [Exact assignment and replay report](result.json)

The three-copy transform, block model and projector replay are from Shub Ware's [positivity bridge](../three-copy-positivity-bridge/README.md). The nested and erasure checks reuse the [free-erasure experiment](../free-erasure-grams/README.md). This establishes feasibility of their finite intersection. The full sampled contraction lift with the new keys, shared Fourier blocks and pure tensor realization remain open.

To replay without solving, append --verify to the registered command and use the published result.json path.
