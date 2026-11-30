# Four-copy Haar harmonic constraints on the paired-swap law

The [mixed differences](four-copy-nested-postselection.md) separate the effects of conditioning on independent sites. The same four-copy law separates each conditioned site's degree-one and degree-two dependence on its Haar qutrit ray. This yields an explicit rational family of matrix inequalities on the existing nine local outcomes.

## Positive kernels for qutrit rays

For Haar qutrit rays \(x,y\), put \(t=|\langle x,y\rangle|^2\). With \(x\) fixed, \(t\) has density \(2(1-t)\) on \([0,1]\). The squared moduli of a Haar qutrit are independent exponential variables divided by their sum, which gives this density. The first three orthogonal polynomials for this measure, normalized to one at \(t=1\), are
\[
L_0(t)=1,\qquad L_1(t)=\frac{3t-1}{2},\qquad
L_2(t)=\frac{10t^2-8t+1}{3}.
\]
Their squared norms are \(1,1/8,1/27\), obtained from \(\mathbb E[t^j]=2/((j+1)(j+2))\).

Let \(V_m\) be the real space of degree at most \(m\) polynomials in the entries of the rank-one projector \(P_x=|x\rangle\langle x|\), viewed as functions of the ray. Use the Haar inner product and take \(V_{-1}=0\). The orthogonal projector onto \(V_m\ominus V_{m-1}\) has kernel \(K_m(x,y)=\sum_i e_i(x)e_i(y)\) for any orthonormal basis of that space. By unitary invariance its value depends only on \(t\). For fixed \(x\), the stabilizer of \(x\) averages any degree-\(m\) projector polynomial in \(y\) to a polynomial in \(t\) of degree at most \(m\). Indeed, averaging the phase along \(x\) and the transverse unitary action makes each surviving balanced monomial a scalar times \(t^a(1-t)^b\), with \(a+b\le m\). The kernel belongs to this invariant polynomial space and is orthogonal to the lower degrees. The degree-\(m\) normalized polynomial above is nonzero and belongs to \(V_m\ominus V_{m-1}\), by the same stabilizer averaging argument. Consequently \(K_m\) is a positive multiple of \(L_m(t)\). The reproducing identity \(\int K_m(x,y)^2\,dy=K_m(x,x)\) gives the multiples \(1,8,27\). In particular all three kernels \(L_m(|\langle x,y\rangle|^2)\) are positive semidefinite.

## The rational local operators

At one site define the Hermitian operator
\[
J_m=\iint L_m(|\langle x,y\rangle|^2) P_x^{\otimes2}\otimes P_y^{\otimes2}\,dx\,dy.
\]
It is supported in the \(++\) sector of the two swaps. That sector has one multiplicity vector in each of \((4),(3,1),(2,2)\). The simultaneous local unitary twirl therefore acts by a scalar on each of these three irrep components. For \(x^{\otimes2}y^{\otimes2}\), the squared projection lengths onto them are
\[
w_4(t)=\frac{1+4t+t^2}{6},\qquad
w_{31}(t)=\frac{1-t^2}{2},\qquad
w_{22}(t)=\frac{(1-t)^2}{3}.
\]
For \(w_4\), the 24 permutations have overlap \(1,t,t^2\) according to whether zero, one, or two slots cross between the two pairs. The counts are \(4,16,4\). For \(w_{31}\), exchanging the two pairs acts by \(-1\) on the \(++\) vector of the standard representation and by \(+1\) on the other two components. Its expectation on the product is \(t^2\), giving the negative-eigenvalue weight above. The three weights sum to one.

Divide \(\mathbb E[L_m(t)w_\lambda(t)]\) by the unitary-sector dimensions \(15,15,6\) to obtain the exact eigenvalues of \(J_m\):

| \(m\) | \((4),++\) | \((3,1),++\) | \((2,2),++\) |
|---|---:|---:|---:|
| 0 | \(1/36\) | \(1/36\) | \(1/36\) |
| 1 | \(1/225\) | \(-1/450\) | \(-1/180\) |
| 2 | \(1/8100\) | \(-1/2700\) | \(1/1620\) |

These are coefficients of the local nine-outcome projectors. For example, \(J_0+8J_1+27J_2=P_{(4)}/15\), the fourth-copy Haar projector used for identical rays. The individual \(J_m\) can have negative eigenvalues. The matrices below are positive because the two-copy response functions see positive kernels.

## Matrix inequalities on the count probabilities

For fixed \(S\), write \(r_A(x)\) for the unnormalized two-copy swap probability after product postselection on \(S\), with antisymmetric outcomes \(A\subseteq S^c\). Choose \(m_i\in\{0,1,2\}\) for each \(i\in S\). The matrix indexed by \(A,B\subseteq S^c\) with entries
\[
\iint r_A(x)r_B(y)\prod_{i\in S}L_{m_i}(|\langle x_i,y_i\rangle|^2)\,dx\,dy
\]
is positive semidefinite. For a real linear combination of the \(r_A\), its quadratic form is the Haar inner product against the tensor product of positive kernel operators. Each entry is also the four-copy expectation of \(J_{m_i}\) on \(i\in S\) and the paired swap signs on \(S^c\). It is therefore linear in the site-averaged nine-outcome probabilities.

To compute its coefficient on count \(q_n\), write \(r'\) for the full sign counts of the word having both swaps symmetric on \(S\), and put \(s_m=|\{i\in S:m_i=m\}|\). The coefficient is zero if the count \(n\) has a different sign shape. Otherwise it is
\[
\frac{[z_0^{s_0}z_1^{s_1}z_2^{s_2}]
\prod_{\lambda\in\{(4),(3,1),(2,2)\}}
\left(1+\sum_{m=0}^2 (J_m)_\lambda z_m\right)^{n_{\lambda,++}}}
{\binom{11}{r'}\,\binom{r'_0}{s_0,s_1,s_2,r'_0-|S|}}.
\]
The two denominators count sign words and allocations of the selected positions among the \(++\) sites. The powers enumerate those allocations by local irrep. After averaging, the matrix depends on \(A,B\) through their sizes and intersection. The [subset compression](four-copy-postselection-positivity.md#testing-the-whole-covariance-matrix) can therefore be used again.

The order-zero choices integrate out a local variable, while orders one and two are its two nonconstant orthogonal components in \(V_2\). Each \(r_A(x)\) has degree at most two in the entries of each \(P_{x_i}\). Summing the harmonic matrices with weights \(1,8,27\) per site recovers the identical-ray Gram matrix divided by \(15^{|S|}\). The mixed-difference matrix separates the component where every site of \(S\) has nonzero order, and the present inequalities separate orders one and two within that component.

For \(|S|\le5\), the Fourier directions in the [exact postselection identities](four-copy-nested-postselection.md#exact-fourier-kernels-for-small-postselections) are also kernels of every harmonic matrix with at least one nonzero order. In those directions the response \(\sum_A\chi_R(A)r_A(x)\) is constant. A nonzero-order projector annihilates that constant. These kernel constraints are linear equalities on the count probabilities and can be imposed before the positivity test.

## Exchange of the copy pairs

The global copy permutation \((13)(24)\) exchanges the two swap outcomes while preserving their local irrep labels. The tensor \(\psi^{\otimes4}\) is invariant under it. Consequently the nine-outcome probability of \(n\) equals that of its pair exchange, which interchanges \(-+\) with \(+-\) in each irrep and fixes \(++\) and \(--\).

Use one variable for the total probability of each count orbit. Splitting that mass equally over the orbit members recovers the full symmetric law. For the original swap-shape and mixed-moment constraints, sum the two equations in each exchanged row orbit. The targets agree and the orbit-summed coefficient is the same at either member of a count orbit, so these rows retain integer coefficients. The summed equations recover each original member equation after splitting the masses. A projection bound \(q_n\le c_n u_c\) becomes \(q_{\mathrm{orb}}\le |\mathrm{orb}|c_n u_c\) because pair exchange keeps the irrep shape \(c\) fixed. The same transformation applies to each postselection linear functional by averaging its coefficient over the members. The transpose equations for the harmonic matrices then hold automatically. This removes redundant variables and equations by a symmetry of every actual four-copy law.

## Aggregate postselection columns

The postselection coefficients depend on a probability column only through the sign shape and the counts of the three \(++\) irreps. After pair exchange, use the orbit of the sign shape. Group the probability columns with identical values of these data, and introduce one auxiliary variable equal to the sum of the probabilities in each group. The harmonic, covariance, and scalar postselection rows can then be imposed on the auxiliary masses. The mixed-moment and irrep-projection rows retain their probability columns. The link equations make the two systems equivalent by substitution.

The equality rows on the auxiliary masses can be reduced again by exact elimination in those coordinates, including the right-hand side. For the diagonal-cut screen at eleven sites, this replaces 642 added rows by a basis of 379 and uses 753 auxiliary masses. The projected matrix has 2,058,611 nonzeros and the linked matrix has 633,809. Candidate primal and dual certificates still replay on the original probability columns and the full exact row list.
