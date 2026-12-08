# Purity caps for six-site cross-sign completion

A physical cross-sign edge obeys an additional bound from positivity of the conditioned two-copy operator. For one outside word \(B\), let \(u_i(B)=W^{BB}_{\alpha\alpha}\) be the diagonal-word purity, averaged over retained words \(\alpha\) of weight \(i\) and the site relabelings used in the [six-site completion](https://github.com/wareshubham/AME-11-3/blob/a44e2b9744ee46a586d9f2107985c520ec8a333a/handovers/four-copy-cross-sign/HANDOVER.md). Let \(x_{ij}(B)=(X_{ij})_{BB}\) be the corresponding edge diagonal. Then
\[
 \begin{pmatrix}u_i(B)&x_{ij}(B)\\x_{ij}(B)&u_j(B)\end{pmatrix}\succeq0.
 \tag{1}
\]
For a same-layer edge this reads \(x_{ii}(B)\le u_i(B)\). Both the purities and the edge diagonal are four-copy linear observables. Thus (1) gives a small additional conic constraint in the completion.

To prove it for labeled words \(\alpha,\beta\), write the positive conditioned operator \(R_B\) in blocks on their retained sign spaces. Let \(A=P_\alpha R_B P_\alpha\), \(C=P_\beta R_B P_\beta\), and \(L=P_\alpha R_B P_\beta\). Positivity gives \(L=A^{1/2}KC^{1/2}\) for a contraction \(K\). This follows by Schur complement for positive definite diagonal blocks and by restriction to their supports in the singular case. Then
\[
 \|L\|_F^2=\operatorname{Tr}(A K C K^\dagger)
 \le \|A\|_F\,\|K C K^\dagger\|_F\le \|A\|_F\|C\|_F .
\]
The square of the left side is bounded by the product of the two block purities. The expectation of the edge diagonal in the [cross-sign Gram](four-copy-cross-sign-coherence.md) equals \(\|L\|_F^2\), so the labeled \(2\times2\) matrix is positive. Averaging it over the prescribed site relabelings and the permutations within each weight layer gives (1).

There is an analogous test before averaging over \(B\). For any nonnegative weights \(z_B\), replace \(R_B\) by \(\sum_B z_B R_B\) in the argument. Its off-diagonal squared Frobenius norm is \(z^{\mathsf T}X_{ij}z\), and its two diagonal purities are the corresponding quadratic forms of the diagonal-word overlaps. This gives an entire family of fixed-coefficient \(2\times2\) PSD conditions. Nonnegativity of the weights is needed for the positivity argument.

## Registered audit of the explicit completion

Audit (1) for the [explicit rational completion of the archived seed](cross-sign-degree-inequalities.md#exact-degree-result-and-a-constructive-follow-up). Use the same pinned inputs and normalization, one process, exact rational arithmetic, no seed, a 120-second wall limit and a 1 GiB address-space limit. Recover each \(u_i(B)\) by subtracting the residual diagonal from its flat-spectrum target, and test all outside coordinates of the seven nonzero edge types. A violation excludes that particular completion under (1). The archived diagonal law may admit a different completion.

## Exact replay result

All 112 diagonal coordinates of the seven nonzero edge types pass (1). The calculation used exact fractions and reduced the outside masks by their size, counting each size with its binomial multiplicity. It independently identified the four retained exchange signs from the raw sector character traces. The certificate blob was a84db1822b548af4e49cb5417734cb6fd70ba7fe and the original count-order source blob was 5ae07dc0147bc985326cafbdd6e923a8c3693817.

The diagonal-cap replay leaves the explicit completion feasible for these coordinate tests. It does not test arbitrary nonnegative mixtures \(z\) or the existence of a common resolved four-copy operator. The archived diagonal law still fails the separate [variance equality](paired-swap-variance-row.md#exact-replay-result).
