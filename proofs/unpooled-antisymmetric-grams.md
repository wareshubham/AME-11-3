# Unpooled antisymmetric Gram test on a shared subset

The [pooled antisymmetric Gram](pooled-antisymmetric-grams.md) uses means of the contracted operators with a given number of extra sites. Keeping each extra subset as its own Gram vector gives a stronger necessary condition, while preserving exact site averaging.

Fix \(k=|U|\) between six and ten. Let \(L\) be the complement of \(U\), with size \(l=11-k\). For each proper subset \(A\subsetneq L\), use the centered operator
\[
 V_A=D_{U\cup A,U}-p_{k+|A|}I/3^k,
\]
where \(p_j\) is the labeled two-copy probability of antisymmetry on \(j\) sites. The full extra set can be omitted because global two-copy parity gives \(p_{11}=0\). The Gram of all these operators and \(\rho_U^{\mathsf T}-I/3^k\) is positive. Averaging over all labeled identifications of \(U,L\) preserves positivity. The entries among \(V_A\) depend only on \(a=|A|,b=|B|,t=|A\cap B|\); the extra row depends only on \(a\) and is [the existing three-copy row](pooled-antisymmetric-grams.md#computing-the-joint-three-copy-row). Thus the matrix is small: at most 32 by 32 including the three-copy row.

## Intersection coefficients

For a four-copy count word \(n\), denote the sign counts by \(r_{-+},r_{+-},r_{--}\). Write \(K_k(n)\) for the signed sum selecting \(k\) equal-minus sites for the shared output interchange, as in the pooled formula. After selecting them, the remaining count of equal-minus sites is \(c=r_{--}-k\). Terms with \(c<0\) vanish. Select the common extras from these sites, in \(\binom ct\) ways. From the remaining sources choose the first-only and second-only extras, requiring the choices to be disjoint. The number of assignments is
\[
 F_{abt}(r)=\binom ct
 \sum_{x,y}
 \binom{c-t}{x}\binom{c-t-x}{y}
 \binom{r_{-+}}{a-t-x}\binom{r_{+-}}{b-t-y}.
\]
Here \(x,y\) assign leftover equal-minus sites to the two disjoint extra sets. Invalid binomial coefficients are zero. All signs from exchanging the contracted outputs reside in \(K_k(n)\), since there is no exchange on extra sites. The normalized centered entry is therefore
\[
 \overline G_{AB}
  =\frac{\sum_n q_n K_k(n)F_{abt}(r)}
   {\binom{11}{k}\binom la\binom at\binom{l-a}{b-t}}
   -\frac{p_{k+a}p_{k+b}}{3^k}.
 \tag{1}
\]
The denominator counts all ordered pairs of extras with the prescribed intersection after choosing \(U\). Averaging (1) over \(A,B\) of given sizes recovers the pooled Gram. The extra dimensions now test differences between same-size choices, which vanish under pooling.

## Registered replay

Test all five matrices with the archived four-copy full Gram witness at aa50fb86 and the factorized PPT witness at 59c8112. Use the original count orderings, resolving the two equal-minus local coefficients by the character trace of \((13)(24)\) on paired sign 3. Compare the mean of each size block with the previously checked pooled entry. Use exact arithmetic, no seed, one process, a 120-second wall limit and 1 GiB address-space limit. Verify PSD by exact symmetric elimination, including a zero-pivot check of the rest of that row. Report exact negative directions or confirm the blocks pass. The test pertains to the archived pair of witnesses.

## Exact parity reduction

Let \(E_B\) be the output operator on \(U\) when the signs on \(L\) are specified exactly, with minus set \(B\). The global two-copy swap fixes the tensor, so \(E_B=0\) unless \(|B|\equiv k\pmod2\). Requiring minus on the extra set \(A\) sums over all sign completions \(B\supseteq A\). Thus \(D_{U\cup A,U}=\sum_{B\supseteq A}E_B\); the same linear identity holds for their centered versions, by taking traces. The exact-word vectors span at most \(2^{l-1}\) directions. Moreover, taking only extras \(A\) of the required parity spans the same space, because the sum over same-parity supersets is triangular with unit diagonal when ordered by decreasing size. This gives a fixed rank bound on the averaged matrix as well: the relations use the same coefficients for every labeling of \(U,L\). The full extra set has the wrong parity, since \(k+l=11\).

## Exact replay result

Both the four-copy-only and the joint matrices pass. Exact rational elimination and independent fraction-free integer elimination agree. The latter cleared a common positive denominator and used exact division at each nonzero pivot. All zero pivots had zero residual rows. The intersection counts also agreed with explicit subset enumeration on small control words, and averaging each size block recovered the earlier pooled entry exactly.

| Shared sites \(k\) | Four-copy dimension | Four-copy rank | Joint rank |
| ---: | ---: | ---: | ---: |
| 6 | 31 | 16 | 17 |
| 7 | 15 | 8 | 9 |
| 8 | 7 | 4 | 5 |
| 9 | 3 | 2 | 3 |
| 10 | 1 | 1 | 2 |

The four-copy witness attains the parity rank bound at every \(k\). It still fails the separate [paired-swap variance equality](paired-swap-variance-row.md#exact-replay-result), so these tests establish compatibility with the unpooled Gram conditions alone.
