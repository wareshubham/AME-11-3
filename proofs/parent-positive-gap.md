# A sharper positive-gap bound for the AME parent Hamiltonian

For every hypothetical pure AME(11,3), the smallest positive eigenvalue of the normalized six-site parent Hamiltonian satisfies \(\Delta<245/526\). This sharpens the preceding \(98/207\) and [\(245/516\) bounds](parent-sector-shadow-bounds.md).

For a normalized ground sector, write \(U=\sum_{i=1}^{11}(1-\operatorname{Tr}\rho_i^2)\). The sector-shadow analysis proves that its five-site rank \(r\) is at least six and, when \(r=6\), that \(U\ge110/23\). We show \(U>922/245\) for \(r\ge7\).

Let \(q_i=1-\lambda_{\max}(\rho_i)\), and sort these miss probabilities in increasing order. Measure the corresponding largest-eigenvalue projections on all sites, and let \(K\) be the number of misses. The sector marginal on each five-set is a rank-\(r\) projection divided by \(r\), so the all-hit probability on any such set is at most \(1/7\). The union bound on the first five sites gives \(\sum_{i=1}^5q_i\ge6/7\). The average all-hit probability over five-sets is \(\mathbb E[\binom{11-K}{5}/462]\le1/7\). The integer inequality \(\binom{11-K}{5}/462\ge(19-5K)/33\) for \(0\le K\le11\) then gives \(\sum_iq_i\ge20/7\).

For miss probability \(q\), the impurity is at least \(q\), since the purity is at most the largest eigenvalue. It is also at least \(2q(1-q)\), by bounding the sum of squares of the other eigenvalues by \(q^2\). Set \(s=q_5\), so \(s\ge6/35\).

If \(s\le1/2\), then on \(s\le q\le1/2\) the concave quadratic \(2q(1-q)\) lies above its chord from \(s\) to \(1/2\). The chord has value \((1-2s)q+s\). For \(q\ge1/2\) the same affine bound holds because \(q\ge(1-2s)q+s\). Thus the last seven sites have this affine bound, and the first four have the bound \(2(1-s)q_i\), which has slope one greater. Summing gives
\[
 U\ge (1-2s)\sum_iq_i+\sum_{i=1}^{4}q_i+7s
 \ge (1-2s)\frac{20}{7}+\frac67-s+7s
 =\frac{26}{7}+\frac{2s}{7}\ge\frac{922}{245}.
\]
Equality would require \(s=6/35\), \(\sum_i q_i=20/7\), and \(q_1=\cdots=q_5=s\). At this \(s\), the affine bound on the last seven sites is strict except at \(q=s\) and \(q=1/2\), by strict concavity on the interval and strict comparison with \(q\) above it. It would follow that \(k\) of the eleven sites have rate \(1/2\) and all others have rate \(6/35\). Their sum can be \(20/7\) only if \(k=68/23\), which is impossible.

If \(s>1/2\), use the impurity bound \(q_i\) on all sites. The first four rates sum to at least \(6/7-s\), and the last seven contribute at least \(7s\). Hence \(U\ge6/7+6s>27/7>922/245\).

This proves \(U>922/245\) at every sector rank, including rank six. For the normalized parent Hamiltonian, the [one-site Weyl trials](parent-ground-algebra.md#upper-bound-on-the-positive-gap) have summed energies 36 and summed squared norm perpendicular to the ground space \(66+3\sum_j p_j U_j\), where the sector probabilities \(p_j\) sum to one. The variational inequality gives \(\Delta<36/(66+3(922/245))=245/526\). The bound allows any ground-space dimension.
