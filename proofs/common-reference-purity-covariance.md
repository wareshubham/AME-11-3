# Haar covariance across five-site cuts at a common reference

Fix a reference qutrit \(i\) of a hypothetical AME(11,3) state. For every five-set \(J\subset i^c\), let \(G_J\) be the traceless Choi Gram of the partition \(i,J,i^c\setminus J\), expressed in the same input basis for every \(J\). For a Haar unit ray \(x\) at the reference, write
\[
 d_J(x)=243\operatorname{Tr}[(\rho^{x}_J)^2]-1
\]
for the five-site purity defect of the normalized conditional state. Then
\[
 \mathbb E[d_J]=\tfrac12,\qquad
 \operatorname{Cov}(d_J,d_K)
   =\tfrac1{10}\left(\operatorname{Tr}(G_JG_K)-\tfrac12\right)
   =\tfrac1{10}\left\langle G_J-I/4,G_K-I/4\right\rangle_{\rm HS}.
 \tag{1}
\]
The covariance matrix of the labeled cuts at the reference has rank at most 27. Its diagonal entries are exactly \(\frac9{10}(v_J-1/6)\), where \(v_J\) is the normalized outer partial-transpose fourth moment from the [fourth-moment identity](partial-transpose-fourth-moment.md).

## The mixed Haar moment

Use the [balanced Choi expansion](parent-commutator-energy.md#the-complementary-choi-grams-coincide). Choose traceless Hermitian eigenbases \(Y_a,W_b\) of the transposed Grams for \(J,K\), orthonormal under normalized trace \(\tau_3\), and let their eigenvalues be \(\lambda_a,\mu_b\). The input \(x\) is expressed in the physical postselection basis, so the transpose in the Choi expansion is absorbed in \(Y_a,W_b\). The expansion gives \(d_J(x)=\sum_a\lambda_a\langle x|Y_a|x\rangle^2\), and likewise for \(K\). The two Grams each have trace two. The projector identities give \(\sum_a\lambda_aY_a^2=\sum_b\mu_bW_b^2=2I_3\). The Haar two-copy formula gives \(\mathbb E[d_J]=1/2\).

Let \(h=\operatorname{Tr}(G_JG_K)=\sum_{a,b}\lambda_a\mu_b\tau_3(Y_aW_b)^2\). In the Haar four-copy formula, the denominator is \(3\cdot4\cdot5\cdot6=360\). Tracelessness eliminates every permutation with a fixed point. For the three double transpositions, the weighted trace numerator is \(36+18h\): the same-type pairing contributes \(9\sum_{a,b}\lambda_a\mu_b=36\), and the two mixed pairings each contribute \(9h\). Of the six four-cycles, four give adjacent equal factors. Together these contribute \(4\operatorname{Tr}[(2I_3)(2I_3)]=48\). The two remaining cycles have alternating factors.

The linearized qutrit Cayley–Hamilton identity from the [commutator analysis](parent-commutator-energy.md#two-exact-local-operator-identities), applied to \(Y_a,W_b\), gives
\[
 \sum_{a,b}\lambda_a\mu_b\tau_3(Y_aW_bY_aW_b)=-2+3h.
\]
The proof uses the same summation as the equal-Gram case: the two terms with adjacent squares total eight under normalized trace, the first term on the right contributes six, the mixed inner-product term contributes \(3h\), and the trace-linear term vanishes by tracelessness. Thus the two alternating cycles contribute \(-12+18h\). The total mixed expectation is \((72+36h)/360=1/5+h/10\). Subtracting the two means' product \(1/4\) gives (1).

## The shared rank constraint

In any common normalized Hermitian traceless basis \(E_1,\ldots,E_8\), the transposed Gram is a real symmetric \(8\times8\) matrix. Its trace is two and its contraction \(\sum_{a,b}G_{ab}E_aE_b\), in the transposed convention, is \(2I_3\). The reference Gram \(I/4\) obeys both identities; the latter follows from \(\sum_a E_a^2=8I_3\). Consequently the centered Gram has zero contraction.

The contraction map from real symmetric \(8\times8\) matrices to Hermitian \(3\times3\) matrices is onto. Its range contains \(I_3\) from the identity Gram. For a rank-one projector \(R\) on the qutrit, the rank-one coefficient matrix corresponding to \(H=R-I/3\) maps to \(H^2=\frac13H+\frac29 I_3\). Hence its range also contains every such \(H\), which span the traceless space. The kernel thus has dimension \(36-9=27\). Formula (1) writes the entire labeled covariance matrix as the Gram of vectors in this same kernel. This gives the rank bound before any average over reference sites or cut labels.

For a single \(J\), substituting \(\operatorname{Tr}(G_J^2)=9v_J-1\) into (1) gives the stated variance. Thus the outer fourth moment fixes the one-cut Haar variance, and all cross-cut covariances at the reference must fit in a single 27-dimensional real space. This is a necessary condition on unrestricted pure AME candidates.
