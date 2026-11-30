# Four-copy overlap inequalities and exact Gram blocks

The [swap-conditioned four-copy equations](four_copy_conditioned_moments.md), all projection bounds, and all 1,882 nontrivial overlap inequalities have a joint rational solution. The [certificate](../certificates/four_copy_overlap_grams.json.gz) has 4,598 positive sector-count weights. It satisfies all 4,603 conditioned and sign-count equations, all representation-conditioned projection bounds, and the lower bounds and Hilbert–Schmidt distance inequalities for conditioned overlaps. The inequalities with an empty retained set already follow from the independent sign-count equations.

The numerical solve proposed a support and active constraints. Rational elimination recovered the weights on the resulting face. The first face attempt violated an inequality exactly. A tighter active-row tolerance led to a solution accepted by the standalone rational verifier.

```sh
python -S experiments/four_copy_overlap_grams.py \
  certificates/four_copy_overlap_grams.json.gz --verify
```

## Decomposition of the averaged overlap matrix

Fix an ordered retained sign pattern with \(a_+\) positive and \(a_-\) negative signs. Set \(\ell=11-a_+-a_-\). The full flags extending this pattern are indexed by outside negative subsets \(X\subseteq[\ell]\) with \(|X|+a_-\) even. The entry of the averaged overlap Gram matrix for flags \(X,Y\) depends on \(i=|X|\), \(j=|Y|\), and \(c=|X\cap Y|\). Its value is
\[
O_{m,a},\qquad m=(11-i-j-a_-+c,\ j-c,\ i-c,\ a_-+c).
\]

Here is a block decomposition with no numerical representation change. Let \(L_i\) be the real space with the \(i\)-subsets of \([\ell]\) as its orthonormal basis. The raising map \(U:L_i\to L_{i+1}\) takes a subset to the sum of its supersets of size \(i+1\). Its adjoint \(D\) lowers the size. Counting common extensions and deletions gives \(DU-UD=(\ell-2i)I\) on \(L_i\). Put \(H_h=\ker D\) in \(L_h\). If \(v\in H_h\), then
\[
D U^k v=k(\ell-2h-k+1)U^{k-1}v.
\]
This follows by induction from the commutator. It shows that the lifts to layers \(h,\ldots,\ell-h\) are injective, with squared norms rescaled by a positive scalar depending only on the two layers. The next lift vanishes. The images of different \(H_h\) are orthogonal, since transferring powers of \(U\) to \(D\) reduces each cross-inner product to the inner product of a raised vector with a vector in \(\ker D\). Also \(U\) is injective below the middle layer, because \(\|Uv\|^2=\|Dv\|^2+(\ell-2i)\|v\|^2\). Thus \(\dim H_h=\binom{\ell}{h}-\binom{\ell}{h-1}\), with \(\binom{\ell}{-1}=0\). Summing those dimensions gives each layer's full dimension.

For fixed \(i,j\), every kernel depending only on \(|X\cap Y|\) is a linear combination of the kernels \(\binom{|X\cap Y|}{k}\). These kernels factor as \(W_{i,k}W_{j,k}^{\mathsf T}\), where \(W_{i,k}=U^{i-k}/(i-k)!\) is the inclusion matrix from \(k\)-sets to \(i\)-sets. The lowering identity shows that this kernel carries the lift of any harmonic vector \(v\in H_h\) to a scalar multiple of the corresponding lift in the other layer, or to zero if \(k<h\). Those scalars are independent of \(v\). Consequently one test matrix across the allowed layers suffices for each \(h\) and each retained sign profile.

For this test choose \(h\) disjoint ordered pairs of outside sites and use the vector on layer \(i\) given by
\[
v_{h,i}(X)=\prod_{r=1}^h(1_{a_r\in X}-1_{b_r\in X}).
\]
Its layer-\(h\) vector is harmonic by cancellation between the two choices in each missing pair. The vector on layer \(i\) is its inclusion lift. The matrix entry is the sum of \(v_{h,i}(X)v_{h,j}(Y)O_{m,a}\) over the two layers. The verifier evaluates it by counting how many of the ordered pairs agree and how many unpaired sites lie in both subsets. It separately checks the coefficients by direct signed subset enumeration. This gives **182 rational blocks of order at most six**. They are jointly positive semidefinite exactly when the full averaged Gram matrices are positive semidefinite.

The rational witness fails exact positive semidefiniteness in **27** blocks. The first failure has \((a_+,a_-,h)=(0,3,1)\) on outside sizes \(1,3,5,7\). The verifier uses Schur complements at positive pivots and checks the off-diagonal row at each zero pivot. The [Lean module](../formalization/Ame11_3/FourCopyPairOverlaps.lean) proves the real quadratic-form facts underlying those steps. The Boolean-layer decomposition and its reduction to the conditional quantum overlaps are proved above.

## Weighted rows from the AME marginal spectrum

Fix one restricted sign pattern \(\alpha\) on \(A\). Let \(P_\alpha\) be its pair projector on \(A\). Summing out the conditioning outside \(A\) gives
\[
M_\alpha=\sum_{\eta:\eta|_A=\alpha} p(\eta)\sigma_{\eta,A}
=P_\alpha\rho_A^{\otimes 2}P_\alpha.
\]
Indeed, the flag projectors outside \(A\) resolve the identity under partial trace. Each conditional density on \(A\) carries its full pattern probability \(p(\eta)\). Since the full original state is pure and every marginal on at most five sites is maximally mixed, \(\rho_A^{\otimes2}\) has operator norm \(q_A=3^{-2\min(|A|,11-|A|)}\). Hence for any \(\epsilon\) extending \(\alpha\),
\[
\sum_{\eta:\eta|_A=\alpha} p(\eta)
       \operatorname{Tr}(\sigma_{\epsilon,A}\sigma_{\eta,A})\le q_A.
\]
This holds with equality if \(|A|\le5\), since \(\rho_A^{\otimes2}=q_A I\) in that case.

After averaging, for a fixed first outside size \(i\) the left side is
\[
\sum_{j,c}\binom{i}{c}\binom{\ell-i}{j-c}s_{j+a_-}\,O_{m,a}.
\]
The two binomial coefficients count the second outside negative set with size \(j\) and intersection \(c\) with the first. The certificate satisfies all 91 such equalities for small \(A\). It violates 22 of the 91 upper bounds for larger \(A\). These comparisons use exact rational numbers.

A [follow-up certificate](four_copy_gram_cuts.md) passes all larger-marginal bounds and 414 Gram inequalities. Feasibility with all Gram blocks imposed and unrestricted AME(11,3) remain open.
