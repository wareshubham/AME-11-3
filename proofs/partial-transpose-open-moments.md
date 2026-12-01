# Operator-valued partial-transpose moments across AME cuts

For a pure tripartite state on \(A,B,C\), the cubic identity for complementary partial transposes holds with a block left untraced:
\[
 \operatorname{Tr}_B[(\rho_{AB}^{\mathsf T_B})^3]
 =\left(\operatorname{Tr}_C[(\rho_{CA}^{\mathsf T_A})^3]\right)^{\mathsf T_A}.
 \tag{1}
\]
The two sides act on \(A\). This strengthens the [scalar cubic identity](partial-transpose-cut-moments.md) and applies regardless of the block dimensions or marginal spectra.

To prove (1), test against any matrix \(W\) on \(A\). The left hand side paired with \(W\) contracts three copies of the full density matrix with the permutation word \((c,c^{-1},1)\) on \(A,B,C\), where \(c=(123)\), and a single insertion \(W\) on one copy of \(A\). This follows by writing the trace of the product of three partially transposed density matrices, then transposing the entire contraction on the three copies of \(B\). Simultaneously multiply all labels on the right by the global cycle \(c\). This preserves the expectation because the three-copy pure vector is invariant under that cycle. It leaves the insertion fixed and changes the labels to \((c^{-1},1,c)\). This is the contraction on \(C,A\) with \(A\) transposed, in which insertion \(W\) corresponds to testing the resulting marginal against \(W^{\mathsf T}\), by the same trace-transpose rule. Since \(W\) was arbitrary, (1) follows.

## Positive cubic block marginals

In a hypothetical pure AME(11,3), split the sites into \(i,J,K\) of sizes \(1,5,5\) and set \(m=243\). Define \(X=m\rho_{JK}^{\mathsf T_K}\) and \(Z=m\rho_{iJ}^{\mathsf T_J}\). Let \(\mathbb E_B\) denote partial trace over a block \(B\), divided by its dimension. The flat marginals and the flat Schmidt spectra give
\[
 \mathbb E_K X=I_J/m,\quad \mathbb E_K X^2=I_J/3,\qquad
 \mathbb E_i Z=\mathbb E_i Z^2=I_J/3.
\]
For the squared identities, tracing out one entire side of the bipartition from \((R^{\mathsf T_B})^2\) gives the corresponding partial trace of \(R^2\), transposed if the retained side is \(B\). In fact, for the partial trace over \(B\), write \(R\) in \(B\)-valued blocks \(R_{ab}\). The entries are sums of \(\operatorname{Tr}(R_{ac}^{\mathsf T}R_{cb}^{\mathsf T})=\operatorname{Tr}(R_{ac}R_{cb})\). For the partial trace over \(A\), use directly the reversal of products of two transposed \(B\)-valued blocks.

The spectral cap gives \(-I\preceq Z\preceq I\). Taking \(\mathbb E_i\) of the positive polynomial operators \((I+Z)(Z-I/2)^2\) and \(Z^2(I-Z)\) gives respectively \(\mathbb E_i Z^3\succeq 0\) and \(\mathbb E_i Z^3\preceq I_J/3\), since the first and second partial moments are scalar. Let \(C_J=\mathbb E_K X^3\). Equation (1) then gives
\[
 C_J=\frac3m(\mathbb E_i Z^3)^{\mathsf T_J},\qquad 0\preceq C_J\preceq I_J/m.
\]
The analogous statement holds on \(K\), by interchanging the outer blocks and transposing the result. The full transpose preserves the order interval.

## A strengthened fourth-moment constraint

Let \(D_J=\mathbb E_K X^4\). The block matrix
\[
 \begin{pmatrix}
  \frac23 I_J & I_J/m-C_J\\
  I_J/m-C_J & \frac13 I_J-D_J
 \end{pmatrix}
 \succeq0
\]
is the partial trace of the operator Gram matrix for \(I\) and \(X\) weighted by \(I-X^2\succeq0\). Its Schur complement yields \(D_J\preceq I_J/3-\tfrac32(I_J/m-C_J)^2\). Also the unweighted Gram matrix of \(I,X,X^2\) is positive. Taking the Schur complement of its first two rows and columns, whose entries are scalar, gives the lower bound. Together,
\[
 \frac19 I_J+
 \frac{(C_J-I_J/(3m))^2}{\,1/3-1/m^2\,}
 \preceq D_J
 \preceq \frac13 I_J-\frac32(I_J/m-C_J)^2 .
\]
In particular normalized trace of the upper bound contains the term \(-\tfrac32\tau_m[(C_J-\tau_m(C_J)I)^2]\) in addition to the scalar-moment bound. The [fourth-moment identity](partial-transpose-fourth-moment.md) identifies \(\tau_m(D_J)\) with one ninth of the squared Gram trace for this same partition. The new block inequality links that quantity to the matrix-valued cubic contraction on the six-site reduction. It is necessary for arbitrary AME candidates.

Direct multiplication on a complex integer \(3|4|5\) tensor verifies (1) exactly for each of the three retained blocks. The identity itself uses pure-state copy symmetry and requires no numerical approximation.

## Computing the fourth-moment matrix from the six-site reduction

In the [Choi Gram eigenbasis](partial-transpose-fourth-moment.md), write \(\rho_{iJ}=(3m)^{-1}\sum_{a=0}^8Y_a\otimes A_a\) with \(\lambda_0=1\), \(Y_0=A_0=I\) on their respective blocks, and \(\tau_m(A_aA_b)=\lambda_a\delta_{ab}\). Then the full operator \(D_J\), rather than just its trace, is determined by the six-site marginal:
\[
 D_J=\frac19\sum_{a=0}^8 \lambda_a A_a^2.
 \tag{2}
\]
To see this, insert an arbitrary matrix on one \(J\)-copy into the fourth-moment contraction \((1,c,c^{-1})\) on \(i,J,K\), with \(c=(1234)\). Shift the word to \((c,c^2,1)\) as in the trace calculation. The \(J\)-double transposition now has one open cycle and one closed cycle. The open cycle produces \(A_a A_{a'}\) and the closed one gives \(m\lambda_b\). Including the normalization of \(D_J\) gives
\[
 27 D_J=\sum_{a,a',b}\lambda_b\,\tau_3(Y_aY_bY_{a'}Y_b)A_a A_{a'}.
\]
Reversing the cycle convention yields the same expression since the coefficient is symmetric in \(a,a'\).

Define \(L(Y)=\sum_{b=0}^8\lambda_bY_b Y Y_b\). The projector identity gives \(L(I)=3I\). For traceless \(Y\), apply the linearized qutrit Cayley–Hamilton identity from the [commutator analysis](parent-commutator-energy.md#two-exact-local-operator-identities) to each \(Y_b\), \(b\ge1\), with perturbation \(Y\). The two terms containing \(Y_b^2\) sum to \(4Y\) on the left. The first term on the right sums to \(3Y\), the second to \(3\sum_{b=1}^8\lambda_b\tau_3(Y_bY)Y_b\), and the last vanishes because \(\sum_{b=1}^8\lambda_bY_b^2=2I\). Including the \(b=0\) term then gives \(L(Y_a)=3\lambda_aY_a\) for every \(a\). Hence the coefficient in the double sum is \(3\lambda_a\delta_{aa'}\), proving (2).

The cubic transfer (1) and the fourth-moment transfer (2) put both sides of the block inequality on the same six-site reduction. The formulas before and after transfer were compared numerically in dimensions \(3|m|m\) for \(m=3,4,5\), using the identity, shift and clock matrices as the three flag slices. The operator entries agreed within \(10^{-12}\).
