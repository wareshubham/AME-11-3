# Single-copy trace identities on a two-qutrit complement

Let \(\rho\) be a normalized pure AME(11,3) state, let \(S\) have nine sites, and fix the ordered complement \(T=\{a,b\}\). Use the [swap Fourier matrices and labeled compressions](three_copy_swap_compression.md)
\[
F_J=\operatorname{Tr}_S[V_J\rho^{\otimes2}]
=\sum_{r\subseteq S}(-1)^{|J\cap r|}M_r,
\qquad
M_r=\operatorname{Tr}_S\left[\prod_{s\in S}\frac{I+(-1)^{1_{s\in r}}V_s}{2}\,\rho^{\otimes2}\right].
\]
Here \(V_s\) swaps the two copies of site \(s\). A subscript 1 or 2 on an individual site indicates one copy.

## Exact trace on a single copy of a site

For \(|J|=4\), write \(\rho_{J T}\) in matrix blocks \(R_{uv}\) on \(T\), indexed by a basis of \(J\). Then
\[
F_J=\sum_{u,v}R_{uv}\otimes R_{vu},\qquad
\operatorname{Tr}_{a_2}F_J=\frac{\rho_T^{(1)}\otimes I_{b_2}}{3^5}
=\frac{I_{a_1b_1b_2}}{3^7}.
\]
In fact, \(\rho_{Jb}=I/3^5\) gives \(\operatorname{Tr}_a R_{vu}=\delta_{uv} I_b/3^5\). By interchanging the sites and the copies, tracing any one of the four qutrit factors gives the scalar on the three remaining factors. For a general complement \(T\) and \(U\subseteq T\), the same proof gives
\[
\operatorname{Tr}_{U_2}F_J=3^{-|J|-2|T|+|U|}I
\quad\text{if } |T|\le5\text{ and }|J|+|T|-|U|\le5.
\]

## Fine-label cancellation across parities

The [fine decomposition](three_copy_fine_budget.md) uses ordered labels \(t_{SS},t_{AA},d_{SS},d_{AA},d_{SA},d_{AS},o_{SS},o_{SA},o_{AS}\), with \(t\) trivial, \(d\) adjoint, and \(o\) the remaining irreducible subspace. Let \(\Pi_x\) be the orthogonal projection onto local label \(x\). Let \(K\) trace the second copy at \(a\). The squared Hilbert–Schmidt gain of \(K\) on each of the first six labels is respectively
\[
m_x=2,\ 1,\ 5/4,\ 1/4,\ 3/4,\ 3/4 .
\]
For the trivial labels this follows by tracing the normalized symmetric and antisymmetric projectors. For a traceless Hermitian \(H\), the adjoint of \(K\) restricted to block \((\alpha,\beta)\) maps \(H\) to \(Q_\alpha(H\otimes I)Q_\beta\). Its partial trace is \((3+\alpha+\beta)H/4\) by expanding \(Q_\alpha=(I+\alpha V_a)/2\). Each block contains one adjoint irreducible space, so this computes its squared singular value. The remaining label spaces trace to zero.

Fix the label \(\ell\) at \(b\). For a traceless output at \(a\), the global swap parity requires exactly two surviving inputs: \(x=d_{SS},y=d_{AA}\) when \(\ell\) lies in a diagonal swap block, and \(x=d_{SA},y=d_{AS}\) when \(\ell\) lies in an off-diagonal block. These paired inputs have opposite global parity in both cases. For scalar output at \(a\) and nontrivial diagonal \(\ell\) at \(b\), the two inputs are \(x=t_{SS},y=t_{AA}\). In all these cases the scalar from the first identity has zero projection. Consequently, for every degree-four \(J\),
\[
(K\Pi_x\otimes\Pi_\ell)F_J+(K\Pi_y\otimes\Pi_\ell)F_J=0.
\]

For each pair separately, only one parity of \(r\) contributes to the \(x,\ell\) label of \(M_r\), and the opposite parity contributes to \(y,\ell\). As in the [two-qutrit Fourier derivation](three_copy_two_site_fourier.md), the label projections of \(M_r\) have only degree-four coefficients on their parity class. Indeed for \(|J|\le3\), \(F_J\) is scalar since \(\rho_{JT}\) is maximally mixed. On either parity class the characters \(\chi_r(J)=(-1)^{|r\cap J|}\) for \(|J|\le4\) form an orthogonal basis. For every degree-four character, \(\chi_{S\setminus r}(J)=\chi_r(J)\). Fourier inversion of the cancellation now gives the pointwise identity
\[
(K\Pi_x\otimes\Pi_\ell)M_r=-(K\Pi_y\otimes\Pi_\ell)M_{S\setminus r}.
\]
In particular,
\[
m_x\|(\Pi_x\otimes\Pi_\ell)M_r\|_F^2
=m_y\|(\Pi_y\otimes\Pi_\ell)M_{S\setminus r}\|_F^2.
\]
The vector identity also gives equality of the scaled Fourier Gram matrices across all four-site \(J\). These assertions hold before averaging over the choice of sites.

## Exact count equations

With the existing permutation-averaged count law \(w\), put \(c(k;x,\ell)\) for the count obtained from \(9-k\) trivial \(SS\) and \(k\) trivial \(AA\) labels by adjoining \(x,\ell\). The squared norm for a labeled word of weight \(k\) equals \(6^{9-k}3^k w_{c(k;x,\ell)}/\binom{11}{c(k;x,\ell)}\). The equations are therefore linear in \(w\). Pairing a weight of the first input with weight \(9-k\) of the second input gives five rows per label triple, with gain ratios \(5:1\) on the diagonal adjoint blocks, \(1:1\) on the off-diagonal adjoint blocks, and \(2:1\) on the trivial pair.

The test keeps 35 adjoint equations for the three nontrivial diagonal and four off-diagonal choices of \(\ell\), and five scalar equations for \(\ell=o_{SS}\). Other pairs with one trivial label and one adjoint label already vanish by swap compression. The five scalar equations repeat the order-ten complementary-word relations. The checker also reconstructs the scaled energies independently using the inverse of the Johnson projection table and checks all six gains by explicit integer matrix contractions.

## Result and replay

The incumbent R04u law fails 22 of the 40 word equations and 17 equations in the equivalent Johnson basis. Its first nonzero signed residual, after clearing the word equation to primitive integer coefficients, is \(35035/502245723211776\).

A bounded re-fit recovered a rational basis with 1,363 mass columns and 41 active higher-moment equations. Exact replay checks nonnegative masses, all prior cumulative constraints, all 40 word equations, and all 40 Johnson-basis equations. The same fixed three-copy witness remains feasible under this strengthened relaxation. Unrestricted AME(11,3) remains open.

~~~sh
OPENBLAS_NUM_THREADS=1 python -B experiments/three_copy_half_trace.py \
  certificates/three_copy_factorized_ppt_extension.json \
  experiments/r04u-tripartition-gap.output.json \
  --verify experiments/r04v-two-site-half-trace.output.json
~~~

[Registration](../experiments/r04v-two-site-half-trace.manifest.json) · [Rational basis and exact audit](../experiments/r04v-two-site-half-trace.output.json) · [Experiment log](../results/experiments.jsonl)
