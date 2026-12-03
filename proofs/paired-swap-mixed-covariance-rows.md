# Paired-swap identities for mixed conditional purity covariances

The [paired-swap variance row](paired-swap-variance-row.md) compares a conditional purity with itself. The same relation holds for two different five-site cuts at a common reference. It produces exact rational rows for each intersection size on the existing nine-outcome law, without adding moment variables.

Fix \(i\) and five-sets \(J,K\subseteq i^c\), and put \(m=243\). On four copies put swap \((12)\) at each site in \(J\) and swap \((34)\) at each site in \(K\), multiplying them on the intersection. Use identity at the remaining sites outside \(i\). Let \(H_{JK}\) be the expectation with \(P_{(4)}\), the fully symmetric projector, at \(i\). Let \(L_{JK}\) instead use the pair-exchange permutation \((13)(24)\) at \(i\). Then
\[
 6H_{JK}-L_{JK}=\frac7{3m^2}.
 \tag{1}
\]

## Labeled calculation

For the same Haar ray \(x\) at \(i\), let \(p_J(x),p_K(x)\) be the two conditional purities. The four-copy Haar identity gives \(\mathbb E[p_J(x)p_K(x)]=81H_{JK}/15\), with the four factors of three from normalized postselection. The [mixed covariance theorem](common-reference-purity-covariance.md) gives
\[
 m^2\mathbb E[p_J(x)p_K(x)]=\tfrac94+\tfrac1{10}\left(h-\tfrac12\right),
 \qquad h=\operatorname{Tr}(G_JG_K).
\]
For the pair-exchange term, after contracting the exterior of each pair independently, the first pair produces
\[
 M_J=\frac1{9m}\sum_{a=0}^8\lambda_a Y_a\otimes Y_a
\]
on the two reference copies. This follows from the Choi expansion of \(\rho_{iJ}\) and \(\operatorname{Tr}(A_aA_b)=m\lambda_a\delta_{ab}\) in its Gram eigenbasis. The identity direction has \(Y_0=I\) and \(\lambda_0=1\). The second pair produces \(M_K\) with its own eigenbasis, on the same reference space. Since \((13)(24)\) exchanges the two entire pairs, \(L_{JK}=\operatorname{Tr}(M_JM_K)=(1+h)/(9m^2)\), using \(\operatorname{Tr}(Y_aW_b)=3\tau_3(Y_aW_b)\). These equations imply (1). When \(J=K\), \(L_{JJ}\) equals the outer fourth trace by the [fourth-moment identity](partial-transpose-fourth-moment.md).

## Rows in the count law

Use the [nine-outcome order](outer-fourth-paired-swaps.md). For count vector \(n\) and reference outcome \(a\) with \(n_a>0\), let \(r_h^{(a)}\) be the outside sign counts after removing one occurrence of that outcome. For \(t=|J\cap K|\) define the integer
\[
 S_t(r)=[u^{5-t}v^{5-t}w^t]\prod_{h=(h_1,h_2)}
 (1+h_1u+h_2v+h_1h_2w)^{r_h}.
\]
The four terms respectively assign a site to neither cut, to \(J\) alone, to \(K\) alone, or to both. Thus \(S_t\) is the signed sum over all ordered choices of \(J,K\) on the ten outside sites with the indicated intersection. Their total number is \(\binom{10}{5}\binom5t^2\).

At \(i\), pair exchange acts diagonally after compression, with diagonal
\[
 b=(1,-1,0,0,1,1,-1,0,0).
\]
Indeed on the standard equal-sign line represented by \((1,1,-1,-1)\) it acts by minus one. Its sign twist has the same factor because the double transposition is even. The double transposition lies in the kernel of the action on the three pairings, so its factor on both lines in \((2,2)\) is one. It fixes the trivial line. The other components flip unequal paired signs. They vanish after compression because all outside factors are diagonal in the two signs, and the full tensor has positive global sign for each pair.

Consequently, for every \(t=0,\ldots,5\), the site-averaged law \(q_n\) satisfies
\[
 \sum_n q_n \sum_{a:\,n_a>0}
 n_a(6\mathbf 1_{a=0}-b_a) S_t(r^{(a)})
 =\frac{7\cdot11\binom{10}{5}\binom5t^2}{3m^2}.
 \tag{2}
\]
This is just (1) summed over labeled references and ordered pairs of cuts at the given intersection. The coefficients use the paired-swap law alone. Complementary cuts give equal conditional purities and equal Grams, so a pure AME tensor must also identify the individual \(H\) and \(L\) averages at \(t\) and \(5-t\). Equation (2) supplies a direct way to impose the mixed identity in a site-averaged feasibility model. Feasibility with all these rows remains to be tested.
