# Exact vanishing of the first Haar harmonic for flat marginals

For any hypothetical pure AME(11,3) state, conditioning on a single qutrit gives two-copy swap responses whose first Haar harmonic vanishes identically. Thus the entire one-site order-one matrix in the [four-copy harmonic test](four-copy-harmonic-postselection.md) is zero. Its identical-ray paired-swap matrix also obeys explicit entrywise bounds. Both statements follow from flat marginal spectra and hold before site averaging.

## A flat bipartite moment identity

Let \(Z\) be a positive operator on \(A\otimes B\), where \(A\) has dimension \(D\). Assume \(Z^2=\gamma Z\), \(\operatorname{Tr}_A Z=\beta I_B\), and \(\operatorname{Tr}_B Z=\alpha I_A\). For a Haar unit vector \(x\) on \(A\), put \(P_x=|x\rangle\langle x|\) and \(B_x=\langle x|Z|x\rangle\), an operator on \(B\). For an arbitrary Hermitian \(H\) on \(A\), the Haar three-copy projector gives
\[
\begin{aligned}
D(D+1)(D+2)\,\mathbb E[\operatorname{Tr}(B_x^2)\operatorname{Tr}(HP_x)]
={}&\operatorname{Tr}(H)\bigl\{\operatorname{Tr}[(\operatorname{Tr}_A Z)^2]
 +\operatorname{Tr}(Z^2)\bigr\}\\
&+2\operatorname{Tr}[Z(H\otimes\operatorname{Tr}_A Z)]
 +2\operatorname{Tr}[(H\otimes I_B)Z^2].
\end{aligned}
\]
To see this, write \(\operatorname{Tr}(B_x^2)\) using the swap on the two \(B\) factors and expand the Haar average of \(P_x^{\otimes3}\) as the six \(A\)-copy permutations divided by \(D(D+1)(D+2)\). The identity and the transposition of the two \(Z\) copies give the two terms with \(\operatorname{Tr}H\). The transpositions joining \(H\) to one \(Z\) copy give the partial-trace term. The two three-cycles join \(H\) with the two factors in \(Z^2\).

For traceless \(H\), the right-hand side vanishes. The partial-trace term is \(\beta\alpha\operatorname{Tr} H\), and the \(Z^2\) term is \(\gamma\alpha\operatorname{Tr} H\). Thus the function \(x\mapsto\operatorname{Tr}(B_x^2)\) is orthogonal to every traceless degree-one function \(x\mapsto\operatorname{Tr}(H P_x)\).

## Conditional swap probabilities

Fix a set \(S\) of at most five sites and take \(x\) Haar in the entire subsystem \(S\), of dimension \(D=3^{|S|}\). For every subset \(T\subseteq S^c\) the unnormalized pure postselection has equal purities on \(T\) and \(S^c\setminus T\). Use the smaller of those two sets as \(B\). Its size is at most five. With \(A=S\) and \(Z=\rho_{S B}\), both partial traces in the lemma are scalar because the \(S\) and \(B\) marginals are maximally mixed. The full \(S B\) marginal has flat nonzero spectrum by the pure-state Schmidt relation to its complement and AME maximal mixing on the smaller side. The lemma therefore applies to every conditional purity. The local swap response \(r_A(x)\) for any antisymmetric set \(A\subseteq S^c\) is a signed sum of these purities, so its first harmonic vanishes as well.

For a single site \(S=\{i\}\), this is exactly the local Haar harmonic test of order one. It gives a zero matrix for every \(i\). For larger \(S\), the statement concerns Haar rays in the full block \(S\). Those rays include entangled probes, and their moments use the permutations of whole-block copies.

In the nine-outcome site-averaged law, let \(r\) be a full sign shape with at least one \(++\) site. Let \(m_0,m_1,m_4\) count the three \(++\) irrep labels \((4),(3,1),(2,2)\) in the order of the [harmonic operators](four-copy-harmonic-postselection.md#the-rational-local-operators). The vanishing is the exact linear equation
\[
\sum_{m:\mathrm{sign}(m)=r} q_m(4m_0-2m_1-5m_4)=0.
\]
The omitted factor is the positive normalization of the selected \(++\) site and of \(J_1\).

## Entrywise bounds on the one-site paired-swap matrix

For a single site \(i\), let \(T_A\) be the positive operator on \(\operatorname{Sym}^2\mathbb C^3\) representing \(r_A(x)\), so \(r_A(x)=\langle x^{\otimes2}|T_A|x^{\otimes2}\rangle\). It is obtained by compressing the positive swap projector on the complement to the two copies of the postselection map. Its trace is the full unconditioned labeled swap probability \(p_{|A|}\) with a symmetric outcome on \(i\), by the two-copy Haar identity. The first harmonic of \(r_A\) vanishes exactly when \(\operatorname{Tr}_2 T_A\) is scalar. Indeed the three-copy Haar calculation for \(T_A\otimes H\) has two \(\operatorname{Tr}T_A\operatorname{Tr} H\) terms and four \(\operatorname{Tr}[(\operatorname{Tr}_2 T_A)H]\) terms, since \(T_A\) is supported on the symmetric subspace. Thus \(\operatorname{Tr}_2 T_A=p_{|A|}I_3/3\).

The four-copy symmetric projector gives
\[
M_{AB}(\{i\})=\frac7{18}p_{|A|}p_{|B|}
+\frac16\operatorname{Tr}(T_AT_B).
\]
Indeed the trace \(\operatorname{Tr}[(T_A\otimes T_B)P_{\mathrm{sym},4}]\) is the same paired-swap entry by the four-copy Haar formula. Among the 24 permutations, four preserve both pairs and give \(\operatorname{Tr}T_A\operatorname{Tr}T_B\). Sixteen exchange one slot from each pair and give \(\operatorname{Tr}[(\operatorname{Tr}_2 T_A)(\operatorname{Tr}_2 T_B)]\). Four exchange the two pairs and give \(\operatorname{Tr}(T_AT_B)\). Substituting the scalar marginals yields the formula. Thus
\[
\frac7{18}p_{|A|}p_{|B|}\ \le\ M_{AB}(\{i\})\
\le\ \frac59p_{|A|}p_{|B|}.
\]
Here \(0\le\operatorname{Tr}(T_AT_B)\le\operatorname{Tr}T_A\operatorname{Tr}T_B\) by positivity. Both bounds are linear on the same nine-outcome law and survive averaging over sites.
