# Swap-count identities for four and five disjoint transpositions

This extends the [small-support permutation result](small-permutation-symmetry.md) to the negative eigenvalue of a product of four disjoint transpositions. It also gives necessary symmetry-sector probabilities for four or five swaps.

Suppose \(\psi\) is a pure AME(11,3). Measure the commuting pair swaps \(F_1,\dots,F_m\) for disjoint pairs of sites, with \(m=4\) or \(5\). Let \(X_i=(1-F_i)/2\) denote the indicator of the antisymmetric outcome. The antisymmetric subspace has rank three on two qutrits, so \(\mathbb E X_i=1/3\) by the two-site marginal. The four-site marginal on any two pairs is maximally mixed, so \(\mathbb E X_iX_j=1/9\) for distinct pairs. Thus the count \(K=\sum_i X_i\) has
\[
\mathbb E K=m/3,\qquad \mathbb E K(K-1)=m(m-1)/9.
\]
If \(\psi\) has eigenvalue \(\lambda\) under \(\prod_i F_i\), only counts with \((-1)^K=\lambda\) are possible.

For four swaps and negative eigenvalue, \(K\) lies in \(\{1,3\}\), where \(K(K-1)=3(K-1)\). The first moment would give \(\mathbb E K(K-1)=1\), whereas the four-site marginals give \(4/3\). This excludes the negative eigenspace.

For four swaps and positive eigenvalue, \(K\) lies in \(\{0,2,4\}\), where \(K(K-1)-K\) is zero except at four, where it is eight. The two moments agree, so \(K=4\) has probability zero. Each exact two-minus pattern then has probability \(1/9\), from its own pair marginal. The all-plus pattern has probability \(1/3\).

For five swaps, parity leaves three possible counts. Normalization and the two count moments determine the count probabilities:
\[
\begin{array}{c|c|c}
\lambda & K & \Pr(K)\ \text{in the indicated order}\\
\hline
+1 & 0,2,4 & 17/72,\ 25/36,\ 5/72\\
-1 & 1,3,5 & 25/36,\ 5/18,\ 1/36
\end{array}
\]
Both five-swap distributions also satisfy all the individual pair constraints when spread uniformly within each count. The surviving distributions are necessary conditions on permutation eigenstates. They give no state construction.
