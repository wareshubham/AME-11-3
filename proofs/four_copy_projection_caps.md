# Exact feasibility with four-copy projection bounds

The [independent-pair model](four_copy_pair_moments.md) remains feasible after imposing all representation-conditioned projection bounds. The [rational certificate](../certificates/four_copy_projection_caps.json.gz) has 1,403 positive weights. It satisfies all 1,378 equations and every bound on the 18,651 allowed joint sector counts.

For a fixed word of representation labels with count profile \(a\), the sign projectors partition the representation space into rank-one sectors. The compression of each sign projector to the invariant subspace has trace \(q(n)\). Therefore the count coefficients
\[
c_n=q(n)\frac{M(n)}{M(a)}
\]
sum over the profile to the dimension of that invariant subspace. The ratio of multinomial coefficients counts the sign allocations for one fixed representation word. The verifier checks the sum independently for every profile using the four \(S_4\) characters and their five conjugacy classes.

All caps of the form \(p_n\le c_n\sum_{n':a(n')=a}p_{n'}\) become equalities within a rank-one profile, because the coefficients sum to one. The solve used these equalities and averaged under exchange of the two copy pairs. This left 10,270 bundle weights in 340 profiles and 987 nontrivial inequality rows. The numerical result proposed the positive coordinates and active bounds. Exact rational elimination on that face recovered the certificate, and a standalone verifier checked the original equations and bounds without relying on the numerical solve or compression.

```sh
python -S experiments/four_copy_projection_caps.py \
  certificates/four_copy_projection_caps.json.gz --verify
```

## Further equations that fix the full swap weight

Let \(A\) be a fixed five-site set. Keep both copies in pair \(12\) on every site and keep copies \(3,4\) only on \(A\). For any pure AME candidate, independence of copies and maximal mixing on \(A\) give the operator
\[
\rho_1\otimes\rho_2\otimes (I/3^5)_{3,A}\otimes (I/3^5)_{4,A}.
\]
At a site of \(A\), let \(Q_i\) be a local sector projector of rank \(d_i\), and let \(\epsilon_i\) be its swap-\((12)\) sign. Tracing \(Q_i\) over copies \(3,4\) gives \((d_i/r_{\epsilon_i})P_{\epsilon_i}^{12}\), where \(P^{12}_+\) and \(P^{12}_-\) are the symmetric and antisymmetric projectors, with ranks \(r_+=6\) and \(r_-=3\). The partial trace is supported on that sign sector and is scalar there because it commutes with the diagonal \(U(3)\) action and both sign sectors are irreducible. Its trace fixes the scalar. Including the two maximally mixed qutrits contributes a factor of \(1/9\).

Fix a sector word on \(A\) and a swap-\((12)\) sign pattern on \(A^c\). The joint probability is therefore \(s_b\prod_{j\in A}d_{i_j}/(9r_{\epsilon_{i_j}})\), where \(b\) is the total number of negative signs on all eleven sites and \(s_b\) is the exact probability of that complete sign pattern. After symmetrizing over sites, let \(b(n)\) and \(b(k)\) count the swap-\((12)\) negatives in the full and retained sector counts. Then
\[
\sum_{\substack{n\ge k\\b(n)=b}}p_n\prod_i\binom{n_i}{k_i}
=
\binom{11}{5}\binom{5}{k}\binom{6}{\,b-b(k)\,}s_b
\prod_i\left(\frac{d_i}{9r_{\epsilon_i}}\right)^{k_i}.
\]
The right side counts the possible ordered retained sector words and the complementary sign patterns. A binomial coefficient with an out-of-range lower index is zero. Summing over \(b\) recovers the original five-site equations. [Lean](../formalization/Ame11_3/FourCopyPairMoments.lean) checks the finite swap probability summation used here.

The projection-cap certificate violates all 4,512 nontrivial equations of this form. For example, with ten swap-\((12)\) negatives and all five retained sectors equal to \([211]\) with signs \(-+\), its left side is zero and the required value is \(77/34012224\) in the normalization above.

The new equations separate by the total swap weight \(b\). The existing full sign-count equations also separate by this weight. This gives independent linear tests for each even \(b\) before including the projection caps, which can couple different weights. A [follow-up certificate](four_copy_conditioned_moments.md) satisfies the conditioned equations and projection bounds together. Unrestricted AME(11,3) remains open.
