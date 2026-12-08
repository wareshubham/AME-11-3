# Four complementary vectors on a common two-ket boundary

**Result.** Any unrestricted AME(11,3) state must have at least one of its 24 real, site-averaged irreducible three-copy contraction values differ from 3^(-11) by more than 53% of that value. A common rational assignment to the tested third-, fourth-, fifth- and sixth-order moments satisfies this bound and all the tested Gram constraints. Existence of a pure state with these moments remains open. [Exact separation](#necessary-inequality-for-every-unrestricted-ame-candidate) · [Common assignment](#joint-result)

At main revision `9668414`, each of the 16 three-part partitions passes separately. The four partitions of 11 with largest part at most five have positive residual norm. Couple their complementary vectors to one another and to the original two-ket vector. For each partition use consecutive site blocks in ascending order of size and route the two free slots to the two unoccupied bras in increasing order. Include every site-wise partial swap of every vector. This gives five families of 2,048 vectors. Simultaneous boundary swaps translate the two mask labels by the same element of (Z/2)^11. Walsh transformation reduces positivity to one five-by-five real matrix for each frequency mask. A negative quadratic form derived using AME identities alone would exclude every pure state.

Each off-diagonal overlap of two complementary vectors, including an independent swap mask, is a contraction on four copies. Use the previous row generator and terminal reducer pinned at the input revision. Keep a single variable per reduced real, site-averaged terminal. Mark absent coordinates unknown. First check the wiring and positivity against an exact four-qutrit AME. Audit the previous assignment using only determined entries or certified bounds. Search the joint Fourier blocks for a rational completion or an exact separating inequality. Try zero and constant choices for free fourth moments, followed if necessary by sparse linear constraints from rational vectors in the Fourier blocks. Distinguish a section with pinned third moments from the unrestricted claim. Check new constraints against the old six-copy system if a common assignment can be recovered. Reproduce key conclusions via a separately coded gluing and character evaluation.

Use one CPU, one numerical-library thread, a 1 GiB address-space cap and 240 seconds per pass. Enumeration uses no sampling. The old coordinate order uses seed 113006. From the root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B experiments/four-copy-shared-boundary/check.py

Save the audit and independent replay in result.json and replay.json in this directory. Preserve exact witnesses or separating weights alongside the results.

## Conic recovery and separation

The first audit at `2dda992` finds 564 frequency masks with a failing fully specified principal submatrix of the incumbent. Fit the 794 distinct fourth moments as variables in the affine Fourier blocks. Start with the previous 24 third moments fixed and then release them for any unrestricted separation attempt. Compress masks by counts in consecutive site runs common to the four partitions. Scale each complementary vector by 243 and include optimized diagram radii. Use a bounded conic solve or separating cuts with rational post-verification. If the solver suggests strict infeasibility, independently check rational positive-semidefinite dual tests with an outward rather than inward bound on each variable. If feasible, verify rational substitution on every uncompressed mask and attempt to join with the previous six-copy constraints. Retain numerical-only outcomes as such.

## Common feasibility with the earlier equations

The isolated conic solve at `8cdea80` returned a strict exact dual for the uniform third-moment choice, and a rational feasible assignment with free third moments. Test a direct lift by pinning that assignment in the previous 30,000-row model. If necessary use a bounded alternating or joint fit that keeps both sets of constraints. Verify any proposed common point against all earlier and current blocks. Independently reconstruct the dual using the conjugate pair of open diagrams, signed binomial sums on each equal-site type, and rational positive-semidefinite factors. Inspect whether the separator also works on unrestricted third moments with outward order bounds.

The direct pin failed. The proposed free-third assignment already violates 71 fully specified sampled row occurrences. Project each original row onto the 818 tested moments by bounding each missing term with its outward order radius and any known nonnegative sign. Add the directly applicable signs and rational tangent tests of the old two-vector cones. These are necessary linear conditions on the unrestricted problem. Retain a rational derivation for every projected inequality used in any claim of separation. Try a simultaneous conic fit before attempting another six-copy lift. A new isolated witness cannot resolve the joint problem by itself.

## Necessary inequality for every unrestricted AME candidate

Write m₁,…,m₂₄ for the real, site-averaged irreducible three-copy permutation contractions in the previous coordinate convention. Every unrestricted AME(11,3) state must satisfy

    max_j |3^11 m_j − 1| ≥ 3838221658316628171604466917 / 7236558707946795784120000000 > 0.53039.

In particular no choice of fourth moments can extend the common value m_j = 3^(-11) used by the previous six-copy assignment. This rules out a whole neighborhood around that assignment's third moments. It leaves asymmetric moment values available to a possible state.

To obtain the bound, write the full real Gram matrix at frequency B as M_B. Its five vector families consist of the two-ket family and the four complementary families ordered as in the registration. These are Gram matrices after taking real parts and averaging the *same* site relabeling over all rows and columns. Thus each M_B is positive semidefinite. For an odd frequency the first row and column vanish, since swapping the two entire ket copies fixes their product. Use D = diag(1,243,243,243,243), restricted to the retained rows. The certificate gives integer factors R_B for 320 representative masks and proves the linear inequality

    0 ≤ Σ_B Tr(R_B R_Bᵀ D M_B D) / 10^20.

The sum uses each listed mask once. The coefficients of the 794 fourth moments can be bounded in absolute value using their independently verified contraction-order bounds. After setting all 24 third moments to 3^(-11), the resulting upper bound for the sum is

    −65249768191382678917275937589 / 729000000000000000000000000000.

Changing all third moments by at most δ can increase this upper bound by at most δ times the sum of the absolute third-moment coefficients. Dividing the deficit by that coefficient sum gives the stated normalized deviation. The replay independently glues the two open diagrams, sums the signed mask counts in each site type, recomputes every radius by the cut-width recurrence and checks the separation in rational arithmetic.

With the third moments free, a rational assignment passes all 2,048 new five-family blocks and all 818 individual moment bounds. The independent replay checks all 31 nonempty principal minors per frequency class. The classes cover every labeled frequency. A direct attempt to pin this particular assignment in the earlier six-copy feasibility search failed. An exact assignment to the common Fourier blocks alone gives no pure tensor.

[Integer PSD factors](fixed-dual.json) · [Rational Fourier assignment and solve](fit.json) · [Independent exact replay](replay.json) · [Incumbent audit](result.json) · [Direct lift attempt](lift.json)

The projected fit satisfies 1 projected equality and 2,566 projected inequalities exactly. Pinning its individual coordinates also fails the inner six-copy LP. Allow the overlapping coordinates to move during one joint LP run. Minimize the scaled distance to the projected Fourier point, adding separating eigenvector cuts with a positive search buffer for any failing frequency blocks. Use at most 12 LP iterations and the same per-pass limit. Reconstruct candidate old coordinates exactly and check all original tests and new Fourier blocks to accept a shared witness.

If the maximum-distance fit exhausts its cut budget, try the same 12-iteration search minimizing the sum of coordinate displacements. This allows unconstrained moments to stay at their Fourier-feasible center when a separate moment sets the largest unavoidable displacement. Both objectives only guide the search.

The maximum-distance run retained its first four LP solutions. HiGHS reached the 1 GiB address-space limit in the next solve. Cap each subsequent separation round at the 24 most negative directions and retain the original resource limits.

### Reproduction

From the repository root, compile the three small programs and run each Python command on one available CPU. Python requires NumPy and SciPy. The conic search uses Clarabel 0.11.1. The independent Fourier and dual replay uses only the standard library and the width executable.

    d=experiments/four-copy-shared-boundary
    c++ -std=c++17 -O2 experiments/six-copy-reflection/mirrors.cpp -o /tmp/ame113-mirrors
    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/orders.cpp -o /tmp/ame113-order-bounds
    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o /tmp/ame113-split-widths
    export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
    run_ame() { taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B "$@"; }
    run_ame "$d/check.py"
    run_ame "$d/fit.py" /tmp/ame113-order-bounds /tmp/ame113-shared-fit.json
    run_ame "$d/replay.py" /tmp/ame113-split-widths
    run_ame "$d/project.py" /tmp/ame113-mirrors /tmp/ame113-order-bounds "$d/fit.json" /tmp/ame113-shared-projected.json
    run_ame "$d/replay.py" /tmp/ame113-split-widths --moments "$d/projected.json"
    run_ame "$d/lift.py" /tmp/ame113-mirrors /tmp/ame113-order-bounds "$d/projected.json" /tmp/ame113-shared-projected-lift.json
    run_ame "$d/coupled.py" /tmp/ame113-mirrors /tmp/ame113-order-bounds "$d/projected.json" /tmp/ame113-shared-sum.json --distance sum

The audit of the previous assignment found 564 labeled frequencies with a negative, fully specified principal submatrix. Some other entries are unavailable in that assignment. For a four-qutrit AME control the program forms the open vectors explicitly from the nine ternary codewords and matches 160 direct integer tensor overlaps to the reduced permutation diagrams.

The [projected assignment](projected.json) also passes all 2,048 Fourier blocks and the individual radii under independent replay. Its own exact substitution passed the projected linear constraints. The two fixed-coordinate lift attempts returned numerical infeasibility for their sufficient LP restrictions. [Original lift](lift.json) · [Projected lift](projected-lift.json) · [Maximum-distance run](max-distance.json)

## Joint result

Allowing the shared coordinates to move gave a single exact assignment on 64,947 terminal coordinates. The sum-distance search reached a positive numerical Fourier margin in its sixth LP, after 65 buffered linear cuts. Rational elimination restored the tight faces of the earlier system. The exact acceptance tests use the original quadratic conditions.

The independent replay reconstructs the full column order and checks every retained condition: 30,000 sampled equations, 64,947 optimized norm bounds, 284 reflection signs, 445 closure inequalities, 18,960 earlier split Grams, all 16 prior swap-boundary partitions, and all 2,048 shared frequency Grams. Consequently this collection of necessary conditions admits a common solution. A contradiction will require additional conditions on a single physical tensor. The four chosen partitions have consecutive site blocks in a fixed relative alignment. Changing the relative assignments of sites between partitions gives further joint Gram matrices involving the same moments.

[Full rational assignment](assignment.json.gz) · [Bounded search log](coupled.json) · [Independent joint replay](joint-replay.json)

The previous 64,569 columns are followed by the lexicographically sorted new terminals from the shared Fourier blocks. Replay from the repository root with the command defined above:

    run_ame "$d/replay.py" /tmp/ame113-split-widths --joint "$d/assignment.json.gz"

## Cross-check of the concurrent swap-sector audit

Main advanced to `585e18c` during publication. It adds a distinct test splitting two kets from sampled three- and four-copy diagrams and twisting the open wires at one site. Reuse its exact sector audit on the new 64,947-coordinate witness and the same selected centers. Include the new known terminals, and check any first negative sector independently with that revision's wire-rebuilding checker. Use the same single-CPU 240-second/1 GiB limit. Save the result in sector-crosscheck.json. These additional inequalities were outside the joint fit.

All 660 three-copy configurations in the additional audit have fully determined entries here, and both swap sectors pass in every case. Of 1,320 four-copy configurations, 959 have fully determined entries. There are 114 negative antisymmetric-sector determinants and 12 negative symmetric-sector determinants among those configurations. These are sector occurrences and may share a configuration. A separate checker rebuilt the first failed diagram in each sector and verified its negative determinant. The new rational assignment therefore cannot be the moments of an actual AME tensor. Joint feasibility after imposing these additional conditions on variable moments remains unresolved. [Counts and exact failures](sector-crosscheck.json)

    run_ame "$d/sector_crosscheck.py" > /tmp/ame113-sector-crosscheck.json
    run_ame experiments/six-copy-swap-resolved/check_examples.py /tmp/ame113-sector-crosscheck.json
