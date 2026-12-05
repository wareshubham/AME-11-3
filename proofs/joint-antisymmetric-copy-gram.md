# A joint antisymmetric moment bound on two, three and four copies

Let \(S\) have \(k\) sites, \(6\le k\le10\), in a hypothetical pure AME(11,3). Use \(p_2,p_3\) for the all-antisymmetric probabilities of the [large-subset bound](large-subset-antisymmetric-copy-bound.md) on two and three copies. Put \(d=3^k\), \(r=3^{11-k}\), and let \(u\) be the four-copy expectation of the following local operator on every site of \(S\), with identity outside \(S\):
\[
 L_{\rm loc}=(13)(24)\,P_{12}^{-}P_{34}^{-}.
\]
Then
\[
 \begin{pmatrix}
  1/r-1/d & d p_3-p_2/d\\
  d p_3-p_2/d & u-p_2^2/d
 \end{pmatrix}\succeq0.
 \tag{1}
\]
The two-copy probability is fixed by the AME purities. Consequently this is a linear matrix inequality in one three-copy probability and one four-copy expectation, with exact rational coefficients. It survives averaging over labeled \(S\) of each size.

## Proof and four-copy observable

Use \(D=B_S\rho_S^{\otimes2}B_S^\dagger\) from the [antisymmetric probability bound](large-subset-antisymmetric-copy-bound.md). Then \(\operatorname{Tr}D=p_2\) and \(\operatorname{Tr}(D\rho_S^{\mathsf T})=d p_3\). The operator \(\rho_S^{\mathsf T}\) has purity \(1/r\). The Hilbert–Schmidt Gram of \(\rho_S^{\mathsf T}-I/d\) and \(D-p_2 I/d\) is therefore (1), provided \(u=\operatorname{Tr}(D^2)\).

For that identity, take two copies of \(D\) and contract the swap of their output spaces. At every site of \(S\), the two maps \(B_S\) identify the two antisymmetric input pairs with dual qutrits. Swapping the outputs pulls back to pair exchange \((13)(24)\) on the input pairs, with each pair projected antisymmetric. Thus the swapped trace on the two contracted outputs is the stated four-copy expectation.

In the [nine-outcome paired-swap order](outer-fourth-paired-swaps.md), the local operator has eigenvalues \(+1\) on \((2,2),--\) and \(-1\) on \((2,1,1),--\), and zero on the other outcomes. In fact the pair-exchange double transposition acts trivially on the representation on the three pairings. On the standard \(++\) line it acts by minus one, and on the sign-twisted \(--\) line the same eigenvalue applies, since the double transposition is even. Thus the averaged \(u\) is the linear observable
\[
 \frac1{\binom{11}k}\sum_n q_n\sum_{j=0}^k (-1)^j
      \binom{n_6}{j}\binom{n_5}{k-j}.
\]
The counts \(n_5,n_6\) are the two \(--\) irrep counts. For instance, (1) requires \(u\ge p_2^2/d\) without fixing any three-copy witness. It couples \(u\) more tightly to \(p_3\) when \(p_3\) is available.

## Registered replay

Audit the fixed fourth-coordinate bound \(u\ge p_2^2/d\) on the archived [full Gram certificate](../certificates/four_copy_full_gram_sdp.json.gz), using the input and count-order implementation at aa50fb86. Also test the determinant using the exact three-copy probabilities of the [large-subset replay](large-subset-antisymmetric-copy-bound.md#exact-replay-result) with this specific archived pair of witnesses. Use one process, exact rational arithmetic, no seed, a 120-second wall bound and a 1 GiB address-space cap. A failing determinant excludes the two particular witnesses jointly unless \(u\ge p_2^2/d\) already fails, in which case the four-copy witness alone is excluded. Neither outcome decides the strengthened relaxation.

## Exact replay result

The archived pair passes all five tests. In the raw certificate order, the two minus-minus lines are indices 5 and 8. This follows directly by selecting paired sign 3 in `four_copy_pair_moments.sectors()` and evaluating the character traces at (13)(24). The displayed formula above uses the proof's outcome order. The previous replay incorrectly used raw index 6 for the second line.

At eight sites the corrected purity is approximately 1.1999946660759603e-8. Its reduced Fraction string has SHA-256 digest `d4d867f38d357ecf8b0bec766deb8d6956f2fcbeb3613af08842928a6298b4ee`. The lower-right entries and determinants are strictly positive for every size from six to ten using the archived three-copy point. In increasing site order the determinant approximations are 4.50306e-11, 2.79969e-10, 4.42190e-10, 4.55581e-10, and 7.75174e-10. Signs were checked before conversion from rational arithmetic. The archived four-copy point still fails the independent [variance equality](paired-swap-variance-row.md#exact-replay-result).
