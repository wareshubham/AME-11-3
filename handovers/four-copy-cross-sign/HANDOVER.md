# Local assignment: six-site cross-sign coherence completion

Use source eaedb86 and the variance/Gram solver at c1a8013. This is a follow-on assignment for the 64 GB machine. Check main for pickup or a return first. Preserve the earlier job and its budget. If that job yields a certified unrestricted contradiction, stop. Otherwise test whether a free four-copy law satisfies its original constraints together with the following matrix completion. The law can vary even if the archived seed fails. Do not rerun the earlier job by itself.

## Deterministic model

Use the existing mixed.py full-column, zero-margin model with all its original rows. Fix six retained and five outside sites. Work separately for even and odd swap parity. Index the outside words by the 16 five-bit masks B of that parity in integer order. For each retained weight i of that parity from 0 to 6, build the symmetric 16 by 16 residual D_i from equation (1) at eaedb86. Its diagonal target is swap_probability(i+popcount(B))/3^10. Subtract the unnormalized overlap matrix. For masks B,C with sizes b,c and intersection t, use the existing overlap_rows key ((11-b-c-i+t,c-t,b-t,i+t),6-i,i). Multiply its normalized value by both complete labeled word probabilities before subtraction. A zero-probability word contributes zero overlap; handle it before division. Assemble in original weight coordinates, with pair exchange symmetrized. Do not freeze these residuals at the seed.

Introduce one real symmetric PSD matrix X_ij of order 16 per unordered pair of different retained words, sharing one variable for each pair of weights i<=j within a parity. For i=j include a variable only when binom(6,i)>1. The retained-site permutation average and the real transpose identity justify symmetry under exchanging the endpoints. At this stage the unknowns only have vertex sums and PSD constraints, so averaging over *all* permutations within a weight layer also preserves feasibility. This extra averaging applies only to this completion. For each i impose

    D_i = sum_j (binom(6,j) - indicator(i=j)) X_min(i,j),max(i,j)

over included edges in the same parity. Omit zero coefficients. This shares each edge across its two row equations and tests more than separate positivity of D_i. The 16 outside coordinates keep their labels. The even singleton weights 0 and 6 have no self edges. Leave the odd and even blocks independent. Any physical state supplies a feasible completion by averaging its real resolved Grams. A feasible completion can include entries without a common four-copy realization.

## Execution and return

Implement the sparse extra variables at the assembled cone-program level, with zero extra objective and zero margin. Use the existing Clarabel environment and upper-triangle cone packing, including square-root-of-two scaling for off-diagonals. Do not impose nonnegativity on individual matrix entries. Register the driver revision, hash all inputs and save the model dimensions, scaling and reconstructible column/row map. Preflight controls and assembly get 10 minutes. Use one deterministic full solve, 2 solver threads, 24 GiB address space, 1200 seconds solver time and 1800 seconds external timeout (15 seconds kill grace). Recovery and independent replay each get 600 seconds and the same memory cap. Use measure.py and prlimit as in ../four-copy-variance-gram/HANDOVER.md. Return command, exit codes, logs, peak RSS, elapsed time, and any primal/dual artifact. Record actual pickup separately from this dispatch.

Controls before solving:

1. Check every row of a synthetic completion formed by assigning the identity to every edge. Each residual is 31 times the identity. With only one singleton residual nonzero and all others zero, the isolated positive residual must be infeasible.
2. Use two qutrits on each side, with Schmidt map |a,b> to |a,b+a mod 3>. Form the four labeled two-copy swap projectors on each side. With the conditioned operators scaled by r^2, check the direct trace row sums exactly. In lexicographic sign order (++,+-,-+,--), the retained (++ , --) and outside (++ , --) entry is -27/16. A sign constraint on individual entries would invalidate this control.
3. Expand the reduced degree equations into 32 labeled retained words per parity and compare every coefficient on deterministic test matrices, including same-layer pairs. Check the four-copy overlap normalization directly on a small known flat-Schmidt state.

Return a feasibility claim only with rational weights and completion matrices passing every original constraint and exact PSD and row-sum checks, including an independent labeled replay. For nonexistence, recover an exact dual contradiction for the full free-law model, verify every original-coordinate column and dual PSD block, and independently audit the necessary conditions for arbitrary AME states. A fixed-seed rejection excludes only that seed. Resource exhaustion, solver status alone, or failure to recover exact data is inconclusive.
