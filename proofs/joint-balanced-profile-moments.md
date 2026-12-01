# Joint profile constraints for balanced moments and paired-swap probabilities

The [balanced trace moments](partial-transpose-cut-moments.md) and the [paired-swap probabilities](four-copy-projection-overlaps.md) come from the same invariant state on four copies. They can be coupled before applying the scalar moment matrices. This gives a necessary convex constraint that includes the joint profile audit.

Fix an irrep profile \(c\) and a representative of its local irrep assignments. Let \(\Pi_c=24^{-1}\sum_{g\in S_4}U_g\) be the common-copy invariant projector on the multiplicity space of this assignment, with rank \(r_c\). Write \(F_{ci}\) for the compressed paired-swap count projectors, with the exchange orbit members summed as usual. For each of the three distinct balanced moments, take the indicated permutation word with the identity on the discarded sites and opposite cycles on the retained blocks. Average the corresponding tensor operator over all site assignments with those block sizes, take its Hermitian part, and compress by \(\Pi_c\). Denote the resulting observable by \(T_{c\ell}\).

The site-averaged four-copy tensor gives probability \(s_c\) to the profile. For \(s_c>0\) it gives one conditional density operator \(\rho_c\) on the invariant space. The unconditional orbit masses and balanced-moment contributions are
\[
 q_{ci}=s_c\operatorname{Tr}(\rho_c F_{ci}),\qquad
 b_{c\ell}=s_c\operatorname{Tr}(\rho_c T_{c\ell}).
\]
There are no cross-profile terms because the local permutation operators preserve the irreps. The global unscaled balanced moment is \(\sum_c b_{c\ell}\). In particular the **same** \(s_c\) and \(\rho_c\) must give both the orbit masses and the balanced moments.

## One linear matrix inequality per profile

List the two kinds of observables together as \(O_j\). Write \(\theta_j=\operatorname{Tr}O_j\) and let \(K\) be their centered Hilbert–Schmidt Gram, with \(K_{ij}=\operatorname{Tr}(O_i O_j)-\theta_i\theta_j/r_c\). Let \(z\) be the corresponding vector of unconditional masses and balanced-moment contributions, and put \(w=z-s_c\theta/r_c\). Then
\[
 \begin{pmatrix}
 s_c & w^{\mathsf T}\\
 w & s_c(1-1/r_c)K
 \end{pmatrix}\succeq0.
\]
Indeed the Gram is positive semidefinite by construction. For positive \(s_c\), apply Hilbert–Schmidt Cauchy–Schwarz to \(\rho_c-\Pi_c/r_c\) and any real combination of the centered observables. Its squared norm is at most \(1-1/r_c\). This gives \(ww^{\mathsf T}\preceq s_c^2(1-1/r_c)K\), which is the Schur complement of the displayed block matrix. At zero profile mass, \(z=0\) and the block vanishes. The constraint uses only linear functions of the unknowns.

At fixed orbit masses, this condition can be evaluated with a smaller moment matrix. Project \(\rho_c-\Pi_c/r_c\) orthogonally onto the span of the centered paired-swap effects. If the prescribed orbit offsets are compatible with all linear dependencies, that projection is the unique least-norm representative of those offsets. It is determined by the paired-swap Gram. Its squared norm consumes part of the budget \(1-1/r_c\). Subtracting its contributions from the balanced offsets leaves a second Gram test, now on the residuals of the three balanced observables orthogonal to the effect span. Both residuals and the budget can be computed rationally using an independent column set of the effect Gram.

## Exact coefficients

For a balanced word with block sizes \(b\) and local permutations \(h_1,h_2,h_3\), write \(N_b=\binom{11}{b}\). The trace of its compressed site average is
\[
 \frac{1}{24 N_b}
 \sum_{g\in S_4}
 [x^b]\prod_{\lambda}
 \left(\sum_j x_j\chi_\lambda(g h_j)\right)^{c_\lambda}.
\]
Average the similarly computed inverse word to take the Hermitian part. This coefficient enumerates the assignments of the block labels to the fixed irrep word. It comes from expanding \(\operatorname{Tr}(\Pi_c T_{\rm raw})\).

For its Gram entry against one detailed count effect \(E_m=\Pi_c P_m\Pi_c\), expand \(\operatorname{Tr}(P_m \Pi_c T_{\rm raw}\Pi_c)\). For fixed \(g,g'\) the local coefficient becomes \(\langle v_{\lambda,a},D_\lambda(g h_j g')v_{\lambda,a}\rangle\), where \(v_{\lambda,a}\) is the corresponding normalized paired-swap basis vector. Replace the factor for each \(\lambda\) by the product of those linear forms over \(a\), with powers \(m_{\lambda,a}\). Multiply by \(\prod_\lambda c_\lambda!/\prod_{\lambda,a}m_{\lambda,a}!\), the number of sign words of that count inside the fixed profile. The overall denominator is \(24^2N_b\). For an exchange orbit sum the entries of its detailed members.

For the Gram entry of two balanced words with block sizes \(b,b'\) and local permutations \(h_j,h'_k\), expand \(\operatorname{Tr}(\Pi_c T_{\rm raw}\Pi_c T'_{\rm raw})\). For fixed \(g,g'\), take the coefficient of \(x^b y^{b'}\) in
\[
 \prod_\lambda \left(\sum_{j,k}
       x_j y_k \chi_\lambda(g h_j g' h'_k)\right)^{c_\lambda}.
\]
The overall denominator is \(24^2N_bN_{b'}\). In each word average its original and inverse labels for Hermitian parts. These traces and Gram entries are rational. The local characters are integers, and the rank-one diagonal coefficients are quotients of integer dot products by integer squared norms.

This construction supplies the matrix constraints for a common search over the detailed laws and balanced trace variables. The scalar Hankel and localizing matrices still act on the total balanced moments. Additional operator-valued partial-transpose identities can strengthen this shared model.

The [coefficient evaluator](../experiments/four_copy_balanced_profile.py) implements the three generating functions. The [direct matrix control](../experiments/verify_four_copy_balanced_profile.py) agrees on eight balanced-observable Gram entries and 96 mixed paired-swap and balanced Gram entries.

The [shared profile block builder](../experiments/four_copy_shared_profile.py) combines the detailed exchange orbits with the three unscaled balanced contributions. It checks that the effect traces sum to the profile rank and that the mixed overlaps sum to the corresponding word trace. It emits exact rational separating rows in the same form as the covariance cuts. The associated global blocks use the shared cubic variable with the separate cut normalizations and enforce the two families of scalar moment matrices, the rational cross-cut bound and each profile's mass bound. Direct controls verify complete blocks on two four-site profiles, an independent rank-one calculation on an eleven-site profile and exact rejection after perturbing a zero-variance observable.

The [copy-permutation identity for the outer fourth trace](outer-fourth-paired-swaps.md) expresses that trace exactly in the detailed probabilities at every profile. Substituting it leaves only the shared cubic and the small-cut fourth as potentially independent balanced variables. Both are independent of the paired-swap effects at profile \((4,1,2,4)\), where exact Gram elimination increases the rank from 14 to 16. [Certified projection](../results/four-copy-shared-profile-projection-2026-12-01.md)

## Exact repair of a rational dual proposal

The caps \(\pm b_{c\ell}\le s_c\) also handle rounding errors on free moment columns in a proposed Farkas certificate. They hold because all three \(T_{c\ell}\) are compressions of averages of Hermitian parts of unitaries, so each has operator norm at most one.

Form a rational combination of the exact equations and inequalities, with nonnegative multipliers on inequalities, and write its result as
\[
 \sum_i a_i q_i+\sum_{c,\ell}t_{c\ell} b_{c\ell}\le B.
\]
Here \(q_i\) is the detailed orbit mass, \(c(i)\) is its profile, and \(s_c=\sum_{i:c(i)=c}q_i\). For each \(t_{c\ell}\ne0\), add \(|t_{c\ell}|\) times the cap \(-\operatorname{sgn}(t_{c\ell}) b_{c\ell}-s_c\le0\). This eliminates every free moment column and changes the mass coefficients to \(a_i-\sum_\ell|t_{c(i)\ell}|\). Add \(\delta\) times the normalization equation \(\sum_i q_i=1\), where
\[
 \delta=\max\left(0,\max_i\Bigl(\sum_\ell|t_{c(i)\ell}|-a_i\Bigr)\right).
\]
The resulting mass coefficients are all nonnegative. If \(B+\delta<0\), the repaired combination gives an exact contradiction. The normalization equation is the sum of the paired-swap shape equations. This repair permits independent exact replay of rounded numerical multipliers using only rational arithmetic and the original rows. It requires a strict negative target after repair.
