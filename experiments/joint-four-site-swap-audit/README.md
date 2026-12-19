# Degree-four swap Gram audit

Start at 0f059bd505e1ee5afa2995133cf2ad13bd69e0fc. Rebuild the 144,293-moment witness and the 180 archived swap cuts. Use every overlap through degree three and every available degree-four overlap. Form the uncentered swap Gram with entries given by the purity of the smaller side of the symmetric difference. Verify its eigenvalue lower bound from the exact Walsh spectrum and antipodal symmetry. Use a numerical solve only to propose a rational quadratic trial vector, then certify each comparison with exact bounds. Independently rebuild raw overlaps and a negative quadratic form for a failing cut if present. No moment fitting.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-four-site-swap-audit/run.py /tmp/ame-two-lift-mirrors /tmp/ame-four-site-audit.json

Archive exact diagnostics and a replayable certificate. An exclusion applies to the fixed assignment.

## Verified outcome

Of the 59,400 degree-four overlap occurrences, the fixed moment assignment supplies 53,535. The degree-four Gram test passes on 119 cuts and fails on 61, with all 180 comparisons classified exactly. The certificate for a four-copy cut with ket pair $(0,2)$ uses all 232 overlaps through degree three and 70 available degree-four overlaps. Its rational quadratic residual is strictly negative when recomputed from the raw matchings. [Exact counts and certificate](result.json)

For pure AME(11,3), the Gram entry for swap sets $S,T$ is $3^{-\min(|S\triangle T|,11-|S\triangle T|)}$. On the full Boolean cube, complement symmetry makes the odd Walsh eigenvalues zero. Direct character sums give the positive even eigenvalues, with minimum $24/243$. A vector supported only on sets of size at most four has disjoint support from its complement, so half of its squared norm lies in the even subspace. Thus the least eigenvalue of every Gram tested here is at least $4/81$. The exact eigenvalues agree with the repository's earlier [Walsh swap calculation](../three-copy-boundary-swaps/README.md).

If $r$ is the overlap vector, $G$ its Gram and $D$ the cut diagonal, a rational trial vector $w$ gives an upper bound $D-2w^\mathsf{T}r+w^\mathsf{T}Gw$ on the Schur complement. Subtracting $(81/4)\|r-Gw\|^2$ gives a lower bound. The reported classifications use these rational bounds. The raw certificate independently reduces each selected overlap and evaluates the original uncentered form.

The stronger condition extends Shub Ware's [centered boundary construction](../../proofs/two-site-centered-boundary.md#three-site-extension). It excludes the specified [fixed moment assignment](../joint-all-triple-overlap-lift/README.md). Feasibility with free moments and unrestricted AME(11,3) remain open.
