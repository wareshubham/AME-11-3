# Sampled equation lift of the joint 896-moment witness

Start at 4a0ed4eea78a7647d581fb9a608e7df5c1cf1. Hold its 896 rational Fourier, erasure and PPT coordinates fixed. Regenerate the 30,000 sampled six-copy antisymmetrizer rows using seed 113006 and the unchanged evaluator. Test each fully determined row by exact substitution. If there is an incompatibility, reconstruct its signed permutations independently and calculate how far at least one participating pinned moment must move in units of its width radius. If no wholly pinned row fails, try the archived common-equation fitter and replay any exact completion or separating dual. The other split and swap conditions remain outside this lift.

Use one core, one numerical thread, 1 GiB and 230 seconds. Build the width helper as in the preceding experiments. From the root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 230s prlimit --as=1073741824 python3 -B experiments/joint-fourier-erasure-ppt-equation-lift/run.py /tmp/ame-two-lift-widths /tmp/ame-joint-fourier-equations.json /tmp/ame-joint-fourier-equations.json.gz

Publish the exact result, any checked certificate, and any numerical limitations.

## Exact obstruction to this assignment

Of the 5,940 nonempty sampled rows, 71 have every term fixed by the 896-coordinate assignment. All 71 have nonzero residual. The raw rows have two coefficient scalings. After dividing each row by its leading coefficient, they give one identity:

    M(0,0,0,0,0,7,7,7,7,7,16) = M(0,0,0,0,0,7,7,7,7,7,17),

where M is the real site-averaged four-copy contraction in the repository's lexicographic permutation order. At row 327, the exact residual before dividing by its leading coefficient is -998001/15625000. The verifier explicitly reconstructs the 24 signed permutations and independently reduces their contractions. [Exact row and diagnostic](result.json)

Both participating contractions have width exponent 22, so their magnitude radii are 3^(-11). Any feasible candidate must move at least one of the two moments from its archived value by at least 998001/62500000 of that radius, about 1.597 percent. This follows by bounding the change of the sampled row by the sum of its coefficient magnitudes times their radii and the largest normalized displacement. The fixed assignment therefore has no completion satisfying the sampled equations even when every other contraction can vary.

The row comes from Shub Ware's [six-copy sampler](../six-copy-contractions-2026-12-08/README.md) and uses the [tensor-order width bound](../six-copy-order-bounds/README.md). The earlier frozen Fourier experiment had also reported 71 failed row occurrences for its separate assignment. The current audit applies to the joint 896-coordinate Fourier, erasure and PPT witness. Use --verify to replay the exact certificate. The shared model with the implicated coordinates free remains open.
