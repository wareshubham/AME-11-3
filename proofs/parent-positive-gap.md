# A sharper positive-gap bound for the AME parent Hamiltonian

For every hypothetical pure AME(11,3), the smallest positive eigenvalue of the normalized six-site parent Hamiltonian satisfies \(\Delta\le 98/207\). This sharpens the \(245/516\) bound in the [sector-shadow analysis](parent-sector-shadow-bounds.md).

For a normalized ground sector, write \(U=\sum_{i=1}^{11}(1-\operatorname{Tr}\rho_i^2)\). The sector-shadow analysis proves that its five-site rank \(r\) is at least six and, when \(r=6\), that \(U\ge110/23\). We show \(U\ge164/49\) for \(r\ge7\).

Let \(q_i=1-\lambda_{\max}(\rho_i)\), and sort these miss probabilities in increasing order. Measuring the corresponding largest-eigenvalue projections on all sites gives a classical miss count \(K\). Every five-site projection onto the selected product outcome has probability at most \(1/r\), as the sector marginal is a rank-\(r\) projection divided by \(r\). The union bound on the five smallest rates gives \(\sum_{i=1}^{5}q_i\ge6/7\). The average all-hit probability over five-sets is \(\mathbb E[\binom{11-K}{5}/462]\le1/7\). Using \(\binom{11-K}{5}/462\ge(19-5K)/33\) for integers \(0\le K\le11\) gives \(\sum_iq_i\ge20/7\).

For a site of miss probability \(q\), its impurity is at least \(q\), since purity is at most the largest eigenvalue. It is also at least \(2q(1-q)\), by bounding the sum of squares of the other eigenvalues by \(q^2\). Put \(s=q_5\) and \(t=3/14\).

- If \(s\le t\), the first five impurities are at least \(q_i+(1-2t)q_i\) and the rest are at least \(q_i\). Thus \(U\ge 20/7+(1-2t)6/7=164/49\).
- If \(t\le s\le1/2\), the first four sites contribute at least \(2(1-s)(6/7-s)\). Each of the last seven contributes at least \(2s(1-s)\): for \(s\le q_i\le1/2\) use monotonicity of \(2q_i(1-q_i)\), and for \(q_i>1/2\) use impurity at least \(q_i>1/2\). The combined lower bound is \((1-s)(12s+12/7)\), a concave quadratic. Its endpoint values are \(165/49\) and \(27/7\).
- If \(s>1/2\), the last seven sites contribute more than \(7/2\).

This proves \(U\ge164/49\) at all ranks, including rank six. For the normalized parent Hamiltonian, the [one-site Weyl trials](parent-ground-algebra.md#upper-bound-on-the-positive-gap) have summed energies 36 and summed squared norm perpendicular to the ground space \(66+3\sum_j p_j U_j\), where the sector probabilities \(p_j\) sum to one. The variational inequality therefore gives \(\Delta\le36/(66+3(164/49))=98/207\). The bound allows any ground-space dimension.
