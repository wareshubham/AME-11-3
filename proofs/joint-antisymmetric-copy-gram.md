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

For \(k=6,7,9,10\), the archived pair of witnesses gives a positive lower-right entry and a positive determinant in (1). At \(k=8\) both are negative. In fact the four-copy witness fails even \(u\ge0\): the exact rational \(u\) is negative and approximately \(-2.6016039649048535\cdot10^{-9}\). The SHA-256 digest of its reduced rational Python Fraction string is `f936c51078eecd008d99396bec6f1e38e9e84b43d420acccfaa6cb8d95bba384`. The certificate blob is `a84db1822b548af4e49cb5417734cb6fd70ba7fe` and the count-order source blob is `5ae07dc0147bc985326cafbdd6e923a8c3693817`. An independent exact replay enumerated the eight-subsets of the equal negative paired-sign sites before taking their sign product, and matched the negative rational value.

The joint test on this archived pair is therefore excluded already by the four-copy coordinate alone. This gives an additional exact row for a new feasibility run. The archived four-copy point also fails the separate [variance equality](paired-swap-variance-row.md#exact-replay-result).
