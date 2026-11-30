# Exact irrep proportions with an antisymmetric reference swap

For a hypothetical pure AME(11,3) state, condition on any full pair of labeled two-copy swap outcomes. At a site where at least one pair has the antisymmetric outcome, the conditional proportions of the local \(S_4\) irrep labels are fixed by their dimensions. This yields exact equations on the nine-outcome site-averaged law for every such swap shape.

## Scalar compression in the antisymmetric sector

Fix a reference site \(i\) and a labeled antisymmetric set \(A\subseteq i^c\) for the other ten sites. Let \(M_A\) be the subnormalized operator on the two reference copies after projecting onto that labeled swap word on \(i^c\). It has trace \(p_{|A|+(|A|\bmod2)}\), where \(p_j\) is the probability of a specified full swap word with weight \(j\). It is supported on the reference swap sector with sign \(b=(-1)^{|A|}\), since the global swap fixes the two-copy state. The [single-copy trace identity](three_copy_swap_compression.md#a-single-copy-identity-on-the-complement) gives \(\operatorname{Tr}_2 M_A=\operatorname{Tr}(M_A)I_3/3\).

On the antisymmetric two-qutrit subspace this identity fixes \(M_A\) itself. Identify \(\bigwedge^2\mathbb C^3\) with \(\mathbb C^3\) using the isometry \(C\) defined by \(C|a\rangle=2^{-1/2}\sum_{b,c}\varepsilon_{abc}|b,c\rangle\), where \(\varepsilon\) is the Levi-Civita tensor. For any matrix \(X\) on \(\mathbb C^3\), contraction of the two Levi-Civita tensors gives
\[
\operatorname{Tr}_2(CXC^\dagger)=\frac{(\operatorname{Tr}X)I_3-X^{\mathsf T}}2.
\]
Thus for odd \(|A|\), one has \(M_A=(\operatorname{Tr}M_A)Q_-/3\), where \(Q_-\) is the antisymmetric reference projector.

## Conditional local irrep probabilities

For the four-copy state, the two copy pairs are independent before measuring the reference irrep. After conditioning on their two exterior swap words \(A,B\), the reference operator is \(M_A\otimes M_B\). Write \(h\) for its pair of swap signs. If one sign is minus, the corresponding normalized reference factor is the maximally mixed state on its antisymmetric sector. The other factor can be twirled by \(U^{\otimes2}\) with \(U\) Haar in \(U(3)\) while leaving the first factor fixed. The twirl sends that other factor to the normalized projector onto its swap sector, since both the symmetric and antisymmetric sectors are irreducible under \(U^{\otimes2}\). The simultaneous four-copy twirl preserves each reference \(S_4\) irrep probability. Consequently the irrep probabilities at the reference site, conditional on the specified swap words, are the ranks of the joint local projectors divided by the dimension of their sign sector.

The [nine local outcomes](four-copy-paired-swap-positivity.md#nine-local-outcomes) therefore have the following conditional proportions:

| \(h\) | Larger irrep and proportion | Smaller irrep and proportion |
|---|---|---|
| \(-+\) or \(+-\) | \((3,1)\) with \(5/6\) | \((2,1,1)\) with \(1/6\) |
| \(--\) | \((2,2)\) with \(2/3\) | \((2,1,1)\) with \(1/3\) |

Let \(q_m\) be the nine-outcome count law and \(r=(r_0,r_1,r_2,r_3)\) the full four-sign shape. Write \(c_{\lambda,h}\) for the corresponding proportion in the table. The shape's mass is
\[
Q_r=\binom{11}{r}\,p_{r_1+r_3}p_{r_2+r_3}.
\]
Summing the conditional probability of \((\lambda,h)\) over the \(r_h\) sites with sign \(h\) and over the words with shape \(r\) gives the exact equation
\[
\sum_{m:\operatorname{sign}(m)=r}m_{\lambda,h}\,q_m
= r_h\,c_{\lambda,h}\, Q_r.
\]
The equation for the other irrep in that sign follows from the fixed shape mass. These rows supplement the \(++\)-sector [harmonic vanishing and moment bounds](four-copy-flat-postselection.md).

For the [pair-exchange reduction](four-copy-harmonic-postselection.md#exchange-of-the-copy-pairs), sum the equations over the exchanged shapes and signs. When the shape is fixed by the exchange, sum the two mixed-sign rows within that shape and keep the both-minus row separately. This leaves 114 rows from the 210 labeled-shape equations at eleven sites. They act on the detailed probability columns, since the aggregate Haar features only use the \(++\) counts. A recovered orbit law can be split and checked against all 210 rows.
