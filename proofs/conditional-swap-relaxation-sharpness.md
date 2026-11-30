# Sharpness of the conditional purity interval in the one-reference swap relaxation

The endpoints \(3/7\) and \(4/7\) of the [conditional purity interval](conditional-antisymmetric-map.md) are both attained within the one-reference swap relaxation. More precisely, every positive operator on the symmetric two-qutrit space with the required scalar partial trace extends to a complete collection of positive labeled swap operators satisfying the one-reference trace, Fourier, and partial-word constraints below. The construction is at the level of moment operators.

Use the normalization of the compressed operators in the [conditional antisymmetric proof](conditional-antisymmetric-map.md), so the total of the operators is \(I_9\). Write \(Q_+\) and \(Q_-\) for the symmetric and antisymmetric logical two-copy projections. For \(R\subseteq[10]\), let \(a=|R|\), the number of antisymmetric physical labels. Let \(p_j\) be the probability of any specified full eleven-site outcome with \(j\) antisymmetric sites, from the [two-copy swap probabilities](two-copy-projectors.md). For \(j=0,2,\ldots,10\) its numerators over 62208 are \(1389,363,89,23,5,3\). Odd values vanish. The scalar reference model has
\[
 T_R^{(0)}=\begin{cases}
 (3/2)p_a Q_+ & a\ \text{even},\\
 3p_{a+1}Q_- & a\ \text{odd}.
 \end{cases}
\]
Its trace is nine times the full eleven-site probability, since the missing reference sign is fixed by parity. Its one-copy partial trace is \(\operatorname{Tr}(T_R^{(0)})I_3/3\). For each fixed swap word on at most four specified physical sites, summing over extensions gives its probability for independent swap outcomes with antisymmetric probability \(1/3\), times \(I_9\). Indeed each reference sign and the specified physical signs have the corresponding independent law in the full distribution, since at most five sites are specified. Division by the reference sign probability, \(2/3\) or \(1/3\), gives exactly the scalar coefficients above.

Let \(T\succeq0\) be any operator supported on \(Q_+\) with \(\operatorname{Tr}_2 T=I_3/6912\), and define \(D=T-cQ_+\) with \(c=1/13824\). Since \(\operatorname{Tr}T=6c\), the eigenvalues of \(D\) on \(Q_+\) lie in \([-c,5c]\). Set
\[
 T_R=T_R^{(0)}+\begin{cases}
 -K_5(a)D/252 & a\ \text{even},\\
 0 & a\ \text{odd},
 \end{cases}
 \qquad K_5(a)=\sum_{|J|=5}(-1)^{|J\cap R|}.
\]
The values of \(K_5(a)\) for even \(a\) are \(252,-28,12,-12,28,-252\). In particular \(T_{[10]}=T\). All \(T_R\) are positive. At \(a=10\) this is the assumption on \(T\). For \(a=0,2,4,6,8\) the baseline eigenvalue in units of \(c\) is respectively \(463,121,89/3,23/3,5/3\), and each exceeds \(5|K_5(a)|/252\). For odd \(a\) positivity follows from the baseline.

The modification preserves each trace and one-copy partial trace, since both traces of \(D\) vanish. It preserves all Fourier coefficients of degree at most four and all partial-word sums on at most four sites. To see this, on the even parity class two characters indexed by subsets are orthogonal unless the subsets coincide or are complementary. None of the degree-five characters in \(K_5\) can coincide with or be complementary to a character of degree at most four. The partial-word indicators on up to four sites are linear combinations of those low-degree characters. It follows also that the operators still sum to \(I_9\) and obey the partial-word positivity caps from the [swap-compression analysis](three_copy_swap_compression.md). Complementing all ten labels flips the sign of the correction, as required by the degree-five Fourier identity in that analysis.

Finally take
\[
 T=6c|\Omega\rangle\langle\Omega|,\qquad
 |\Omega\rangle=(|00\rangle+|11\rangle+|22\rangle)/\sqrt3.
\]
It has the stated partial trace. Its expectation on \(x\otimes x\) is \(2c\) at \(x=|0\rangle\) and zero at \(x=(|0\rangle+\mathrm i |1\rangle)/\sqrt2\). Inserting these values into the conditional purity formula gives \(3/7\) and \(4/7\). Thus the labeled positivity, low-degree Fourier data, and scalar partial traces alone cannot tighten the conditional interval. Additional constraints tying the compressed operators to a common pure eleven-qutrit tensor are required.
