# Coupled Gram audit of all available triples

Start at f6b959a1cbaf48b988737287429eaf9257045dc1. For each of the 180 swap cuts, use all available triple overlaps together. Use the centered triple Gram with diagonal 512/729 and disjoint entries 2/729 from proofs/two-site-centered-boundary.md. A numerical solve proposes a vector only. Rational quadratic evaluation and the row-sum lower eigenvalue bound certify each comparison or leave it unclassified. Independently rebuild the raw swap networks and verify an uncentered quadratic certificate for one failing cut. The test fixes the archived assignment.

Seeds 113006 and 113007, one core, one numerical thread, 2 GiB and 290 seconds. No moment fitting.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=2147483648 python3 -B experiments/joint-disjoint-triple-audit/run.py /tmp/ame-two-lift-mirrors /tmp/ame-disjoint-triple.json

Archive exact counts and evidence.

## Verified outcome

The exact audit classifies all 180 cuts. The coupled Gram passes on 145 and fails on 35, using 27,546 available triple overlap occurrences. The earlier [common-site projections](../joint-three-site-buffered-lift/README.md) pass on this same witness. A raw certificate for the four-copy cut with ket pair $(0,2)$ uses 40 available triples and has a strictly negative rational quadratic residual. [Exact counts and replay data](result.json)

For a cut, write $D$ for its diagonal, $L$ for its degree-two Bessel sum and $r$ for the available centered triple overlaps. The triple Gram is $M=(512I+2C)/729$, where $C_{ij}=1$ for disjoint triples. Its least eigenvalue is at least $(512-2d_{\max})/729>0$ by the row-sum bound. For any rational vector $w$, the squared projection contribution $r^\mathsf{T}M^{-1}r$ lies between
$$
2w^\mathsf{T}r-w^\mathsf{T}Mw
\quad\text{and}\quad
2w^\mathsf{T}r-w^\mathsf{T}Mw+\frac{\|r-Mw\|^2}{(512-2d_{\max})/729}.
$$
These bounds follow by completing the square. Subtracting them from $D-L$ gives an exact interval for the Schur complement. The numerical solve supplies $w$. All classifications use rational arithmetic.

The independent certificate expands the centered coefficients into raw swap coefficients, rebuilds their overlaps, and evaluates the uncentered Gram with entries $3^{-\min(|S\triangle T|,11-|S\triangle T|)}$. The negative quadratic residual proves that the specified moment assignment has no realization with the required flat marginals. Feasibility with the moments free and unrestricted AME(11,3) remain open. The Gram correction comes from Shub Ware's [three-site extension of the centered boundary](../../proofs/two-site-centered-boundary.md#three-site-extension).
