# Three-copy PPT feasibility with the erasure moments fixed

Pin input 743a02ddc49edf0cb33053433cdcf5541b9bbcbc. Audit the latest two-site contraction witness against the 303 three-copy positivity blocks of Shub Ware's positivity bridge. Then retain only the third moments among the 105 fixed erasure coordinates and allow the rest of the 24 third moments to move. Test whether this section has a common three-copy PPT assignment inside the existing width bounds. A rational feasible point will establish consistency at three copies for these pins. A rational sum of positive Gram tests with an exact outward bound on the free variables can separate the section. A numerical solve alone has no proof status.

Use the existing moment transform, the archived raw verification of projector probabilities and principal minors, and Clarabel 0.11.1 for one numerical proposal. For a candidate witness verify all 303 blocks, the affine equations, pins and radii exactly. For any proposed separation, verify the rational Gram factors and combine their exact affine coefficients before taking the width envelope. Use seed 113006 only to reconstruct the input coordinate order. One CPU core, one numerical thread, 1 GiB of memory and 230 seconds total.

From repository root, use the width helper build from the two-site experiment and run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 230s prlimit --as=1073741824 python3 -B experiments/free-erasure-ppt-section/run.py /tmp/ame-two-lift-widths /tmp/ame-erasure-ppt.json

Archive the script and exact results. Shared Fourier feasibility and a common higher-copy lift are outside the experiment.

## Exact separation

The archived two-site point determines all 24 third moments. Exact replay of 1,241 principal minors finds 36 failing original blocks and 93 failing partial-transpose blocks. Direct permutation expansion also finds negative projector probabilities for four, eight and ten alternating sites.

A stronger conclusion holds for every point with the same six third moments among the frozen erasure coordinates. The certificate is a sum of 17 rational quadratic forms on the three-copy positivity blocks, each with a positive rational multiplier. If all blocks are positive semidefinite then the sum L is nonnegative. With the six moments fixed, the rational outward width bounds on the 18 remaining moments give

    L ≤ -652961045056344100012706884379332732082749/282744000000000000000000000000000000000000000 < 0.

Thus the fixed erasure section is incompatible with the full three-copy positivity and width conditions even if all other moments can change. The replay independently contracts the quadratic forms into a functional on the signed Schur weights before applying the inverse moment transform. This matches the direct affine coefficient calculation.

Let r_k be the outward width radius of each of the six pinned moments, x_k the value in a hypothetical feasible point, and p_k the archived pin. The same certificate gives

    max_k |x_k−p_k|/r_k ≥ 1958883135169032300038120653137998196248247/280738614518277281033487961030271193500000000 > 0.00697.

Indeed, changing the pinned values by a maximum normalized displacement ε can increase L by at most ε times the sum of each pinned coefficient's absolute value times its radius. The exact negative upper bound forces the displayed minimum displacement. This rules out a neighborhood in the six coordinates, while the unrestricted problem remains open. [Exact factors, margins and projector checks](result.json)

The block construction and independent projector evaluation come from Shub Ware's [three-copy positivity bridge](../three-copy-positivity-bridge/README.md). The initial numerical dual rounding discarded contributions in the unscaled matrices and gave a positive upper envelope. Rounding factors in the normalized blocks and retaining each exact rational block scale recovered the strict separator.

To verify the separator without optimization, append --verify to the registered command and use the published result.json as the report path.
