# AME(11,3) as an erasure code on ten qutrits

Let \(V:\mathbb C^3\to(\mathbb C^3)^{\otimes10}\) be an isometry, \(P=VV^\dagger\), and \(R\) an external qutrit. Define
\[
 |\Psi_V\rangle=\frac1{\sqrt3}\sum_{a=0}^2 |a\rangle_R\,V|a\rangle,
 \qquad \rho=P/3.
\]
Every AME(11,3) vector arises this way for any choice of \(R\), since its one-site marginal is maximally mixed. The converse requires both conditions below.

- For every physical four-set \(E\), the code obeys the **pure erasure equations**. In an orthogonal qutrit Weyl basis these are \(V^\dagger W V=0\) for every nonidentity \(W\) supported on \(E\). Equivalently \(\rho_{RE}=I_{243}/243\), since \(\operatorname{Tr}[(|b\rangle\langle a|\otimes W)\rho_{RE}]=(V^\dagger W V)_{ba}/3\). The identity Weyl gives \(I_3\) on the code. Nonidentity products with smaller supports are included by padding with identities. Ordinary erasure correction allows scalar compressions of these operators. Purity fixes every such scalar at zero.
- For every physical five-set \(S\), \(\rho_S=I_{243}/243\). Equivalently \(\operatorname{Tr}(PW)=0\) for every Weyl \(W\) of physical weight exactly five, once the pure erasure equations hold. These equations follow by expanding the normalized code projector in the Weyl basis. The two groups comprise the 210 five-site cuts containing \(R\) and the 252 physical five-site cuts.

## Defects on the two groups

For a physical four-set \(E\), the squared Hilbert–Schmidt defect is an orthogonal sum:
\[
 243\|\rho_{RE}-I_{243}/243\|_2^2
 =81\|\rho_E-I_{81}/81\|_2^2
 +243\|\rho_{RE}-(I_3/3)\otimes\rho_E\|_2^2.
\]
The second difference has zero partial trace over \(R\), so its inner product with the product term vanishes. The first term measures flatness of the erased marginal. The second measures correlations between the erased sites and the logical reference.

If the pure erasure equations hold, define \(D_S=243\operatorname{Tr}(\rho_S^2)-1\) for each physical five-set and \(A_5=\sum_{\mathrm{wt}(W)=5}|\operatorname{Tr}(\rho W)|^2\). Weyl Parseval gives \(\sum_{|S|=5}D_S=A_5\), since weights one through four vanish and each support of weight five occurs in just one such cut. The exact construction condition on the physical cuts is therefore the scalar equality \(A_5=0\).

For every physical six-set \(F\), its purifying complement is \(R\) and four physical qutrits. The erasure equation fixes its nonzero spectrum to 243 eigenvalues of \(1/243\). Applying Weyl Parseval on \(F\) gives
\[
 \sum_{\substack{S\subset F\\|S|=5}}D_S
 + \sum_{\mathrm{supp}(W)=F}|\operatorname{Tr}(\rho W)|^2=2.
\]
In particular \(D_S\le2\) and \(A_5\le84\), since each five-set lies in five of the 210 six-sets. If a five-set attains \(D_S=2\), every other five-set contained in one of its six-site supersets has zero defect.

## A variational target on code projectors

Write \(A_j=\sum_{\mathrm{wt}(W)=j}|\operatorname{Tr}(\rho W)|^2\), so \(A_0=1\). For any rank-three encoding projector, the physical five-site defect sum and the reference-containing five-site defect sum are respectively
\[
 \sum_{j=1}^{5}\binom{10-j}{5-j} A_j,\qquad
 \frac13\left(\sum_{j=1}^{6}\binom{10-j}{6-j} A_j-420\right).
\]
For the first identity, count the five-sets containing each Weyl support. For the second, use the equality of purities on the two sides of each pure-state cut and count the six-sets of physical sites containing each support. The change from \(3^6\) to \(243\) in the normalization gives the factor \(1/3\).

Both sums are nonnegative on rank-three projectors. Each five-site defect is nonnegative by Hilbert–Schmidt Cauchy–Schwarz. Every physical six-site reduction has rank at most 243 because its purifying complement has dimension 243, so its purity is at least \(1/243\). Therefore an exact construction is equivalent to achieving \(A_1=\cdots=A_5=0\) and \(A_6=420\) on an actual rank-three projector. This formulation uses only the code subspace and is invariant under changes of the logical basis.

## Linear CSS encodings fail already at the pure erasure equations

For a linear ternary CSS stabilizer code of dimension three, write \(C_X,C_Z\subseteq\mathbb F_3^{10}\) for its pure-\(X\) and pure-\(Z\) stabilizer subspaces. Their dimensions sum to nine. Every nonzero vector in \(C_Z^\perp\) defines a normalizer \(X\) operator acting unitarily on the code. The pure erasure equations force its weight to be at least five. The same holds for \(C_X^\perp\) using \(Z\). Since the dimensions of these dual codes sum to eleven, one contains a six-dimensional ternary subcode of minimum distance at least five.

There is no linear ternary \([10,6,\ge5]\) code. Puncturing \(d-1\) positions in a code of minimum distance \(d\) is injective, so its distance would have to be exactly five. Choose a word \(u\) of weight five and project to the five coordinates outside its support. The kernel is precisely \(\langle u\rangle\). Otherwise a word in the kernel independent of \(u\) could be shifted by a multiple of \(u\) to have weight at most three, because the sum of the three weights inside the support is ten. The image then has dimension five, so it contains a word of weight one. Lift that word and shift by a multiple of \(u\) to make the weight inside the support at most three. The total weight is at most four, a contradiction. The CSS argument uses the two linear stabilizer subspaces. The erasure-code equivalence and defect identities apply to all complex encodings.

## Exact graph seed criterion

For a ternary graph representation of \(\Psi_V\), the five-site marginal on \(RE\) is maximally mixed exactly when the crossing matrix on \(RE\mid E^c\) has rank five over \(\mathbb F_3\). Write the physical graph as \(G\) and the reference couplings as \(z\in\mathbb F_3^{10}\). The matrix consists of the four rows of \(G_{E,E^c}\) and the row \(z_{E^c}\). If the first four rows have rank below four, the cut fails for every \(z\). Otherwise precisely the couplings whose restriction lies in their span fail. This lets one enumerate all \(3^{10}\) possible logical couplings of a fixed physical graph using exact row-span tests. [Graph rank check](../experiments/gate_repair.py) · [Reference-coupling screen](../experiments/erasure_reference_neighborhood.py)

A normalized graph state is stationary for every five-cut purity under normalized amplitude variations. Its five-site reduction is \(\Pi/r\) for a rank-\(r\) projector. Since \((\Pi\otimes I)|\Psi_V\rangle=|\Psi_V\rangle\), the derivative of purity along a tangent vector \(h\) is \(4\operatorname{Re}\langle h,\Psi_V\rangle/r=0\). The first-order search started at the graph thus serves as a stationary control. The gate-perturbed and dense checkpoints provide starts away from that stationary point.
