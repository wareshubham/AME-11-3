# Spectral bounds for one-site paired-swap covariance entries

The [one-site four-copy matrix](four-copy-flat-postselection.md#entrywise-bounds-on-the-one-site-paired-swap-matrix) can use the complementary two-copy swap word to bound its entries. The spectral bounds use the two word sizes and apply before site averaging. Identical and complementary words also give sign restrictions.

Fix a reference site \(i\). Use even labeled subsets \(A,B\subseteq i^c\) for the antisymmetric sites of the two words. Write \(a=|A|\), \(b=|B|\), and let \(p_j\) be the fixed probability of a labeled word of full weight \(j\). On the symmetric reference space of dimension six, write the conditional two-copy operator as
\[
M_A=\frac{p_a}{6}I+C_A.
\]
The [complementary-word identity](three_copy_swap_compression.md#ten-specified-trivial-labels) gives \(C_{i^c\setminus A}=-C_A\) and \(\operatorname{Tr}C_A=0\). The [partial-word cap](three_copy_swap_compression.md#spectral-caps-from-partial-swap-words) gives \(M_A\preceq\lambda_a I\), where
\[
\lambda_a=\frac{2^{4-\min(a,4)}}{3^6}.
\]
It follows by summing over extensions of a partial word on four outside sites containing as many of the \(a\) antisymmetric sites as possible. Those sites and the reference have maximally mixed joint reduction. Applying this bound and positivity to \(A\) and its complement gives
\[
\ell_a I\preceq C_A\preceq h_a I,\qquad
\ell_a=\max\!\left(-\frac{p_a}{6},\frac{p_{10-a}}6-\lambda_{10-a}\right),\quad
h_a=\min\!\left(\lambda_a-\frac{p_a}{6},\frac{p_{10-a}}6\right).
\]

For \(j=0,\ldots,6\), set \(s_{a,j}=\min(jh_a,-(6-j)\ell_a)\), and let \(v_{a,j}=s_{a,j}-s_{a,j-1}\) for \(j=1,\ldots,6\). The vector \(v_a\) is nonincreasing, lies in \([\ell_a,h_a]^6\), and sums to zero. Each prefix sum of any decreasing eigenvalue vector of \(C_A\) is bounded by \(s_{a,j}\). The first bound is \(jh_a\) for the prefix itself, and the second is \(-(6-j)\ell_a\) for the negative of its complementary suffix. Thus \(v_a\) majorizes every admissible eigenvalue vector of \(C_A\).

In the two eigenbases the trace pairing is the eigenvalue product weighted by the squared overlaps of the basis vectors, which form a doubly stochastic matrix. Rearrangement and summation by parts using the prefix bounds, once for each spectrum, give
\[
 \sum_{j=1}^6 v_{a,j}v_{b,7-j}
 \ \le\ \operatorname{Tr}(C_A C_B)\
 \le\ \sum_{j=1}^6 v_{a,j}v_{b,j}.
\]
For the lower bound apply the upper bound to \(C_A,-C_B\), whose second extremal spectrum is the negated reverse of \(v_b\). For identical words the lower trace bound can be raised to zero. For complementary words the upper bound can be lowered to zero.

The four-copy symmetric-projector entry is \(5p_ap_b/12+\operatorname{Tr}(C_A C_B)/6\), by the [one-site trace formula](four-copy-flat-postselection.md#entrywise-bounds-on-the-one-site-paired-swap-matrix). Inserting the trace bounds gives two exact linear inequalities on each one-site count-law entry. These inequalities are necessary for the aggregate masses because the entry depends only on the number of local trivial irreps with two symmetric swaps and on the two swap words' sign shape. The envelope uses the spectral and trace information alone. The simultaneous conditional operators can obey additional constraints.
