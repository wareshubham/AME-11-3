# Swap-compression constraints on larger-site moments

Consider a hypothetical pure AME(11,3) state \(\rho\). Use the [complementary-purity notation](three_copy_high_trivial.md) for a chosen set \(S\) of \(k\ge6\) sites, its complement \(T\) of \(t=11-k\) sites, and the positive operator \(M_r\) obtained by projecting the two copies of \(S\) onto a labeled swap word \(r\). Its trace \(q_r\) follows from the full labeled swap distribution. Write \(d=3^t\), \(L=5-t\), and \(V_J\) for the copy swap on a set of sites \(J\).

## Spectral caps from partial swap words

Fix the swap labels on \(A\subset S\) of size at most \(L\). The sum of \(M_r\) over all extensions of this partial word uses only the reduction of \(\rho^{\otimes2}\) to \(A\cup T\). This reduction is maximally mixed. Each symmetric or antisymmetric outcome in \(A\) has probability \(2/3\) or \(1/3\), respectively. The sum is thus \((2/3)^{s_A}(1/3)^{a_A}I_T/d^2\), where \(I_T\) acts on both copies. Since every summand is positive semidefinite, choosing as many antisymmetric sites as possible gives the cap
\[
 M_r\preceq\lambda_r I_T,\qquad
 \lambda_r=\frac{2^{L-\min(a,L)}}{3^L d^2}
\]
for a word with \(a\) antisymmetric labels. This cap applies in place of \(d^{-2}\) in the previous unconditional and conditioned spectral bounds.

For two different complete swap words \(u,v\) on \(T\), write \(q_u=\operatorname{Tr}(P_uM_r)\) and let \(m_u\) be the previous rank bound for \(P_uM_rP_u\). The sum of the squared Frobenius norms of all blocks in its block row is at most \(\lambda_r q_u\), by \(M_r^2\preceq\lambda_r M_r\). Subtracting the diagonal contribution gives
\[
 \|P_uM_rP_v\|_F^2\le
 \min(q_uq_v,\,\lambda_r q_u-q_u^2/m_u,\,\lambda_r q_v-q_v^2/m_v).
\]
The multiplier for each count-law moment is the same as in the previous model.

## A single-copy identity on the complement

The Fourier transform indexed by \(J\subseteq S\) is
\[
 F_J=\sum_r(-1)^{|J\cap r|}M_r
     =\operatorname{Tr}_S[V_J\rho^{\otimes2}],
\]
where \(r\) in a set intersection denotes its antisymmetric sites. The trace removes both copies of \(S\). Because the global swap fixes \(\psi^{\otimes2}\), \(F_{S\setminus J}=V_T F_J\). These matrices preserve the two eigenspaces of \(V_T\). Write \(Q_b=(I+bV_T)/2\) for the projector of sign \(b\).

If \(|J|\le L\), maximal mixing on \(J\cup T\) gives \(F_J=3^{-|J|}I_T/d^2\). If \(|S\setminus J|\le L\), the complement identity determines \(F_J\) from such a scalar. In every other case, \(|J|\le5\) and \(|S\setminus J|\le5\), since \(|S|=L+6\). For both of these sets the swap trace identity gives
\[
 \operatorname{Tr}_{T_2}F_J
 =\operatorname{Tr}_J[(\rho_J\otimes I)\rho_{JT}]
 =3^{-|J|}I/d,
\]
with the analogous identity for the complement. To see the first equality, trace both copies of the reduction to \(J\cup T\) against \(V_J\), then trace the second copy of \(T\). The remaining contraction on the second copy of \(J\) is multiplication by \(\rho_J\) on the first copy. The last equality uses maximal mixing separately on \(J\) and \(T\).

In all cases \(\operatorname{Tr}_{T_2}(Q_b F_J)\) is scalar. In the small-set cases this uses \(\operatorname{Tr}_{T_2}V_T=I\), and in the other cases it uses \(2Q_bF_J=F_J+bF_{S\setminus J}\). Fourier inversion gives the necessary identity
\[
 \operatorname{Tr}_{T_2}M_r=q_r I/d
\]
for every larger-site word.

## Ten specified trivial labels

Now let \(k=10\) and \(t=1\). The complementary operator belongs to a single swap block of dimension \(D_b=6\) for even \(a\) and \(D_b=3\) for odd \(a\). Its trivial component is \((q_r/D_b)Q_b\). All adjoint components vanish by the one-copy identity. Indeed, traceless one-qutrit operators \(H\) give an equivariant map \(H\mapsto Q_b(H\otimes I+I\otimes H)Q_b\). It is nonzero in each block, as seen with \(H=\operatorname{diag}(1,-1,0)\), so its image is the eight-dimensional adjoint subspace in the [label decomposition](three_copy_fine_budget.md). Its pairing with \(M_r\) is twice the pairing of \(\operatorname{Tr}_{T_2}M_r\) with \(H\), which vanishes. The antisymmetric block has just the trivial and adjoint components and is therefore scalar.

For the fixed parity \(b\), define the centered matrices
\[
 A_r=M_r-(q_r/D_b)Q_b\qquad((-1)^{|r|}=b).
\]
Their Fourier coefficients on all characters of degree at most four vanish, because \(Q_bF_J\) is scalar for these \(J\). On the parity class the characters for a set and its complement differ only by the fixed factor \(b\). Representatives of these pairs form an orthogonal basis there. All remaining characters have degree five. Complementing all ten entries of \(r\) stays in the same parity class and reverses every remaining character, so
\[
 A_{\bar r}=-A_r.
\]
In the even block the squared norm \(\|A_r\|_F^2\) is entirely in the 27-dimensional other label. Let \(w_a\) be the count-law weight for ten trivial labels with \(a\) antisymmetric labels and the complementary label other \(SS\). This is the sum of \(11\binom{10}{a}\) events, each of weight \(\|A_r\|_F^2/(6^{10-a}3^a)\). Equating centered norms gives three exact count-law equations
\[
 2^{10-2a}w_a=w_{10-a}\qquad(a=0,2,4).
\]
Every count with ten trivial labels and one adjoint label has zero weight.

The same antipodal identity improves the spectral interval. Let \(c=q_r/D_b\) and \(c'=q_{\bar r}/D_b\). Positivity and the partial-word caps on both matrices put each eigenvalue of \(A_r\) in
\[
 [\ell,h]=[\max(-c,c'-\lambda_{\bar r}),\,\min(\lambda_r-c,c')].
\]
The eigenvalues sum to zero. When \(h>\ell\), shift by \(-\ell\), use the previous capped-squares bound \(U(-D_b\ell,h-\ell)\), then subtract \(D_b\ell^2\). This bounds the centered squared norm. The scalar contribution is \(q_r^2/D_b\). When \(h=\ell\) the centered matrix vanishes. These caps apply to both the unconditional and coincident-swap rows of order ten, since the outside word is unique at fixed parity.

## Exact replay

The [checker](../experiments/three_copy_swap_compression.py) audits the prior law and searches the restricted count model with the tightened intervals. It deletes forbidden columns and adds the three antipodal equations. For numerical row scaling it adds an existing shape-budget equation to each new equality. The sum is equivalent to the original equality because the shape budget is also imposed. The exact verifier separately checks both the forbidden counts and the unshifted antipodal equations.

    OPENBLAS_NUM_THREADS=1 python -B experiments/three_copy_swap_compression.py \
      certificates/three_copy_factorized_ppt_extension.json \
      experiments/r04m-high-trivial.output.json \
      --verify experiments/r04n-swap-compression-basis.output.json

## Audit result

The strengthened model gives 238 strictly smaller upper bounds among 323 larger-site intervals, 11 structurally forbidden columns, and three complementary-word equalities. The prior rational law fails eleven upper bounds and one of the equalities. Its weight \(w_4\) is zero, while \(w_6=1018325/3656158440062976\), so \(4w_4=w_6\) fails. It assigns zero mass to every structurally forbidden column.

An independent exact audit reproduces the endpoints by expansion over labeled partial swaps and verifies the observed moments by counting labeled subsets. It also verifies the single-copy and antipodal identities directly on the analogous three-qutrit GHZ control using integer projected matrices. [Exact audit artifact](../experiments/r04n-swap-compression.output.json) · [Audit and search log](../results/experiments.jsonl)

## Replacement law

The first run used the tightened bounds to recover the prior basis and failed before reaching the solver. Recovering that basis with its original active bounds fixed the audit. The unconditioned solve then returned status 4. The conditioned solve reached crossover, but its numerical cleanup did not return a basis at tolerance `1e-9`. A registered retry used tolerance `1e-8` to recover candidate support indices. Every acceptance check used the same exact rational equations and bounds.

The resulting basis has 1,336 columns and uses 14 active spectral bounds. Exact verification confirms all 323 intervals, every forced zero and all three complementary-word equalities, alongside the 2,002 mixed moments through degree five, 91 swap-shape totals and 860 realignment demands. The strengthened relaxation is feasible for the fixed archived three-copy witness. Unrestricted AME(11,3) remains open. [Rational basis certificate](../experiments/r04n-swap-compression-basis.output.json) · [Conditioned-run record](../experiments/r04n-swap-compression-conditioned.output.json)
