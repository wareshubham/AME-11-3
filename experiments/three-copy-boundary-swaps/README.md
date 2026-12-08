# Gram matrices of partial swaps at a two-ket boundary

Use the verified six-copy witness on main at `f124ee8`. Take any three-copy diagram, cut away two ket vertices, and leave the third ket contracted with the three bras. At each site record the bra hit by the third ket. Up to site and bra permutations this gives a partition (a,b,c) of 11 into at most three parts, including zero parts. The other two outputs can be exchanged independently at every site. Thus the boundary on the ket side carries the vectors u_S obtained from two copies of the state by swapping the sites in S. On the other side is a single vector v, conjugated as necessary to form the inner product.

For unrestricted AME the scalar products of the u_S are exactly 3^(-min(j,11-j)), with j the size of the symmetric difference. The squared norm of v is the expectation in the original state of the product of its marginals on the three disjoint parts. When every part has size at most five this is 3^(-11). For a largest part m greater than five, the other two marginals are identity divided by dimension. Taking the expectation of the remaining marginal gives its purity. The result is 3^(-2(11-m)).

Average the Gram matrix over site permutations and take its real part. For each partition compress by the three within-part swap counts and by u_S=u_(complement of S). Compute the Gram matrix of orbit means exactly using hypergeometric intersections. The all-ones diagonal before compression is checked by the zero-distance purity. Only the invariant block couples to v in the averaged matrix. Its positivity is necessary. Verify the other sectors of the fixed swap kernel by exact Walsh eigenvalues. For a subset of specified overlaps, compute the smallest possible squared norm of v by rational Gram elimination. If this exceeds the prescribed norm on AME-forced entries alone, replay the exact negative quadratic form independently before interpreting the claim. If it exceeds the norm only after using archived moment values, this excludes that assignment. Missing moment coordinates stay free. Record rank, exact gaps, any saturation and whether the full overlap vector was available. In particular identify negative three-vector minors whose two-vector minors pass. A passing single-partition test gives no conclusion about tensor realization.

Use all partitions deterministically, with the original seed 113006 for the archived coordinate order. Exact controls use a known four-qutrit AME with its original wires. Independently replay any explicit negative direction by direct subset counts and independently reduced diagrams. Use one CPU, one numerical-library thread, 1 GiB address space and 240 seconds per pass. Run from the repository root:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B experiments/three-copy-boundary-swaps/check.py

Record the results in result.json and the independent check in replay.json in this directory.

## Shared completion test

At `6e8e164`, two partitions exclude the incumbent, although both have positive Schur slack when only AME-forced entries are used. Test the four nontrivial partitions together, using a single variable for each reduced terminal wherever it appears. Try a common constant for the terminal values and a weighted least-squares fit of the four normalized projection norms, with rational recovery. If the exact Schur tests pass, pin the resulting values in the previous six-copy fit, keeping all its rows, norm bounds, signs, closure and split constraints. Check all of them again from the resulting coordinates. A fit for the four new blocks alone has narrower scope. Use the same resource budget per run and save the joint-search outcome, any witness, and the separate Walsh-transform replay here.

## Exact result

A common rational assignment passes every tested boundary Gram matrix and all conditions verified at `f124ee8`. There are 16 unordered three-part partitions including empty parts. Each matrix includes all 2,048 partial swaps of a two-ket boundary together with the complementary vector. The new assignment sets all 24 irreducible three-copy terminal moments to 1/177147. The full joint search used one additional terminal coordinate. The archive has 64,560 nonzero entries across 64,569 coordinates.

| Sizes of the three parts | Previously specified orbit means | Old assignment | Joint replacement |
| --- | ---: | --- | --- |
| 1, 5, 5 | 36 / 36 | Positive slack | Positive slack |
| 2, 4, 5 | 45 / 45 | Positive slack | Positive slack |
| 3, 3, 5 | 48 / 48 | Negative slack | Positive slack |
| 3, 4, 4 | 49 / 50 | Negative even with the missing overlap optimized | Positive slack |
| Largest part at least six (12 partitions) | All | Zero slack | Zero slack |

Slack is the prescribed squared norm of the complementary vector minus the minimum needed for its overlaps with the swap vectors. For the two failed partitions, the overlaps required approximately 4.21 and 8.36 times the allowed squared norm, respectively. No negative determinant arose from just two individual swap vectors together with the complementary vector among the available entries in these two partitions. The collective constraints exclude the old assignment. The rational replacement proves joint feasibility of the equations and inequalities tested here. Realization by one pure state remains open.

For the independent check, let G be the 2,048 by 2,048 matrix with entries given by the AME purity at the Hamming distance. Walsh characters diagonalize G. The eigenvalue at odd weight is zero. At even weights 0 to 10 they are, in order, 3704/81, 968/81, 712/243, 184/243, 40/243, and 8/81. For the vector of labeled overlaps z, the required norm is the sum of squared unnormalized Walsh coefficients divided by 2,048 times their respective eigenvalues. The odd-weight coefficients vanish since z has equal values on complementary masks. The replay computes this norm in rational arithmetic and minimizes over missing overlaps, reconstructing the terminal diagrams in reverse contraction order. It also rechecks the original 30,000 equations, all 64,569 magnitude bounds, 284 signs, 445 closure inequalities and 18,960 two-vector splits. The positive control uses an exact four-qutrit AME for every partition of four. Its swap kernel has a null direction at weight four, which the verifier of the control handles explicitly.

One Fourier sector already excludes the old assignment for (3,3,5). Choose a frequency mask B containing all three sites of the first part, all three of the second part, and two sites of the last part. The ten choices have a common coefficient h after site averaging. Their squared projection length is 243 h²/8192. Since the total squared norm is 1/177147, every unrestricted AME state must have |h| ≤ 64√2/6561. The old assignment gives |h| = 125919091/7936185600, and the squared projection exceeds its budget by exactly 3869638823546281/2123280160747683840000. The replay sums over the labeled subsets to obtain that excess.

Each tested matrix contains one complementary vector. Compatibility between distinct complementary vectors in a shared Gram matrix would also prescribe their mutual inner products. Those are four-copy contractions and give a further condition on the same unknown state.

[Prior assignment audit](result.json) · [Joint search](joint.json) · [Rational assignment](assignment.json.gz) · [Independent verification](replay.json)

### Reproduction

Run the audit command in the registration above. For joint recovery and independent replay, run the following from the repository root with Python, NumPy, SciPy and a C++17 compiler. The sparse witness uses the previous column order followed by the one new terminal listed in joint.json. An omitted entry within this ordering denotes zero.

    d=experiments/three-copy-boundary-swaps
    c++ -std=c++17 -O2 experiments/six-copy-reflection/mirrors.cpp -o /tmp/ame113-mirrors
    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/orders.cpp -o /tmp/ame113-order-bounds
    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o /tmp/ame113-split-widths
    export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
    taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B "$d/joint.py" /tmp/ame113-mirrors /tmp/ame113-order-bounds --output /tmp/ame113-new-swap-assignment.json.gz
    taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B "$d/replay.py" /tmp/ame113-split-widths

Use a CPU index available to the local process. The replay reads the archived witness directly.
