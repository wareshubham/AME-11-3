# Pooled antisymmetric Gram matrices for common subsets

For a hypothetical AME(11,3), fix a \(k\)-site set \(U\), with \(6\le k\le10\). For every \(S\supseteq U\), let \(D_S\) be the positive operator obtained by applying the [two-copy antisymmetric contraction](large-subset-antisymmetric-copy-bound.md) on \(S\), and put \(D_{S,U}=\operatorname{Tr}_{S\setminus U} D_S\). For each \(a=0,\ldots,11-k\), let \(D_a(U)\) be the mean of \(D_{S,U}\) over \(S\supseteq U\) with \(|S\setminus U|=a\). Its trace \(p_a\) is the fixed two-copy antisymmetric probability on \(k+a\) sites. In particular \(D_{11-k}(U)=0\), since global two-copy parity is positive and eleven antisymmetric signs are odd.

The centered matrix
\[
 G_{ab}(U)=\operatorname{Tr}[D_a(U)D_b(U)]-\frac{p_a p_b}{3^k}
\]
is positive semidefinite as the Hilbert–Schmidt Gram of the centered operators on \(U\). Its average over the \(k\)-sets is an exact linear matrix inequality on the nine-outcome four-copy law. The earlier [antisymmetric purity bound](joint-antisymmetric-copy-gram.md) gives the \(a=b=0\) entry.

## Count coefficients

To evaluate \(\operatorname{Tr}[D_{S,U}D_{T,U}]\), use four copies and exchange the two antisymmetric pairs on \(U\). Outside \(U\), require the first pair antisymmetric on \(S\setminus U\) and the second pair antisymmetric on \(T\setminus U\), without an exchange. This follows from the same output-swap contraction as in the purity bound, except that the contracted outputs outside \(U\) are traced independently.

For a count word \(n\), let \(r_1=r_{-+}+r_{--}\) and \(r_2=r_{+-}+r_{--}\) count minus signs in the two pairs. In the existing outcome order, let \(n_5,n_6\) be the two \(--\) counts. Their exchange eigenvalues are respectively \(+1,-1\). Summing the exchange sign over possible \(U\) gives
\[
 K_k(n)=\sum_{j=0}^{k}(-1)^j\binom{n_6}{j}\binom{n_5}{k-j}.
\]
Once \(U\) is chosen, there are \(r_1-k\) remaining first-minus sites and \(r_2-k\) remaining second-minus sites. The two supersets are chosen independently and may overlap. Thus, writing \(q_n\) for the count law,
\[
 \overline G_{ab}
 =\frac{\sum_n q_n K_k(n)
        \binom{r_1-k}{a}\binom{r_2-k}{b}}
       {\binom{11}{k}\binom{11-k}{a}\binom{11-k}{b}}
   -\frac{p_a p_b}{3^k}.
 \tag{1}
\]
Binomial coefficients with invalid arguments are zero. Terms with \(n_5+n_6<k\) vanish. The matrix is symmetric since copy-pair exchange preserves the law.

There is also a joint extension of (1) with a three-copy row. Add the Gram vector \(\rho_U^{\mathsf T}-I/3^k\), whose squared norm is \(3^{-(11-k)}-3^{-k}\). Its inner product with \(D_a(U)-p_a I/3^k\) is \(3^k b_a(U)-p_a/3^k\). Here \(b_a(U)\) is the mean three-copy probability of a completely antisymmetric outcome on \(U\) and a first-pair antisymmetric outcome on \(S\setminus U\), over the same \(S\). Only the sites of \(U\) contract the third copy, so the factor is \(3^k\) by the Levi-Civita calculation in the [large-subset bound](large-subset-antisymmetric-copy-bound.md). The enlarged Gram is positive, including after site averaging.

## Registered replay

Test (1) on the archived [full Gram certificate](../certificates/four_copy_full_gram_sdp.json.gz) from aa50fb86, using its original count ordering. Use one process, exact fraction arithmetic, no seed, a 120-second wall limit and a 1 GiB address-space limit. Test each \(k=6,\ldots,10\), omitting the identically zero row \(a=11-k\). Report the first negative principal pivot after exact elimination, or confirm positive semidefiniteness, and retain failures. For the eight-site control use the corrected positive purity from the earlier single-subset replay. The replay does not test the enlarged three-copy Gram.

## Exact replay result

All five centered matrices pass. The replay used raw certificate indices 5 and 8 for the two minus-minus lines. These are the proof-order indices 5 and 6 in (1). The initial replay exposed the mismatch because the raw index 6 can have an unequal sign. The [corrected single-subset audit](joint-antisymmetric-copy-gram.md#exact-replay-result) independently records the same mapping and retracts the earlier negative eight-site value.

Exact elimination found no negative pivot. A separate principal-minor calculation verified every nonempty principal minor, including zeros:

| Sites \(k\) | Matrix dimension | Nonnegative principal minors | Zero minors |
| ---: | ---: | ---: | ---: |
| 6 | 5 | 31 | 12 |
| 7 | 4 | 15 | 6 |
| 8 | 3 | 7 | 2 |
| 9 | 2 | 3 | 1 |
| 10 | 1 | 1 | 0 |

The input certificate blob was `a84db1822b548af4e49cb5417734cb6fd70ba7fe` and the count-order source blob was `5ae07dc0147bc985326cafbdd6e923a8c3693817`. The four-copy point still fails the separate [variance equality](paired-swap-variance-row.md#exact-replay-result). These five tests do not resolve feasibility with the enlarged three-copy blocks.

## Computing the joint three-copy row

In the [three-copy signed-count basis](three_copy_ppt_sdp.md), let \((t,A,p,q,r,s)\) denote the counts of the trivial, antisymmetric and four ordered charge types. For a specified \(U\), its \(k\) completely antisymmetric positions must be chosen from the \(A\) entries. The \(q+r\) off-diagonal positions must all be chosen among the \(a\) extra sites, since the identity has no off-diagonal entries on the sites left unmeasured. On an extra site the pair-minus projector \((I-(12))/2\) takes the values \(1\) on the antisymmetric type, \(1/2\) on the charge diagonal types, \(-1/2\) on the charge off-diagonal types, and zero on the trivial type. This uses the convention in which \((12)\) exchanges the two charge labels and has eigenvalue \(-1\) on the antisymmetric line.

Consequently the coefficient multiplying \(x_{(t,A,p,q,r,s)}/4\) in the averaged \(b_a\) is
\[
 \frac{\binom Ak(-1/2)^{q+r}}
      {\binom{11}k\binom{11-k}a}
 \sum_z\binom{A-k}{z}\binom{p+s}{a-q-r-z}\,2^{-(a-q-r-z)} .
\]
The sum includes only valid binomial terms. This counts the remaining extra sites taken from the antisymmetric and charge-diagonal types. For \(a=0\) it reduces to the earlier [large-subset replay](large-subset-antisymmetric-copy-bound.md#exact-replay-result).

Register the joint replay of all five enlarged blocks on the same four-copy witness and the factorized PPT three-copy witness at 59c8112. Use the two pinned count orderings, standard-library rational arithmetic after model construction, one process, no seed, a 120-second wall bound and a 1 GiB address-space limit. Test every principal minor of each enlarged block. Keep the distinct outcomes of the four-copy-only and joint tests. An exact negative minor excludes this pair of archived witnesses under the joint conditions.

## Joint replay result

The two archived witnesses pass all five enlarged blocks. Exact principal-minor calculation gives:

| Sites \(k\) | Matrix dimension | Nonnegative principal minors | Zero minors |
| ---: | ---: | ---: | ---: |
| 6 | 6 | 63 | 24 |
| 7 | 5 | 31 | 12 |
| 8 | 4 | 15 | 4 |
| 9 | 3 | 7 | 2 |
| 10 | 2 | 3 | 0 |

The replay reproduced the independently computed ten-site probability \(1256119/5790786156342337500\) in the added row. The four-copy input and its count ordering were the same as in the earlier pooled audit. The four-copy point still fails the separate variance equality, so passing these joint blocks does not certify the full linked relaxation.
