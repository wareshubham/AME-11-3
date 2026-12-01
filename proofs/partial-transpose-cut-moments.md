# Partial-transpose moment constraints across balanced AME cuts

For a hypothetical pure AME(11,3), split the sites into \(i,J,K\), with sizes \(1,5,5\), and set \(m=243\). For any pair of blocks \(AB\) let \(X_{AB}=m\rho_{AB}^{\mathsf T_B}\), where the transpose is in a product basis on \(B\). All three \(X_{AB}\) are Hermitian contractions. Their unnormalized cubic traces are equal, and the common value lies in \([0,m]\). In particular,
\[
0\le \operatorname{Tr}\big[(\rho_{JK}^{\mathsf T_K})^3\big]\le\frac{1}{m^2},
\qquad
\|\rho_{JK}^{\mathsf T_K}\|_1\ge \frac m3=81.
\]
These are constraints on arbitrary candidates, independent of an encoding or ansatz.

## A partial-transpose cap from both marginals

For any positive \(\sigma_{AB}\) with maximally mixed marginals on dimensions \(d_A,d_B\),
\[
 \|\sigma_{AB}^{\mathsf T_B}\|_\infty\le\frac{1}{\max(d_A,d_B)}.
\]
To see this, write \(\sigma=\sum_j |B_j\rangle\rangle\langle\langle B_j|\) with \(B_j:\mathcal H_B\to\mathcal H_A\) the coefficient matrices of its unnormalized eigenvectors. The marginals give \(\sum_j B_jB_j^\dagger=I_A/d_A\) and \(\sum_j B_j^\dagger B_j=I_B/d_B\). The partial transpose is \(\sum_j(B_j\otimes B_j^\dagger)F\), where \(F:\mathcal H_A\otimes\mathcal H_B\to\mathcal H_B\otimes\mathcal H_A\) swaps the inputs. Factor each summand before \(F\) as \((B_j\otimes I_B)(I_B\otimes B_j^\dagger)\). The norm of the row of first factors times the column of second factors is at most \(1/d_A\), by the first marginal identity. Factoring in the reverse tensor order through \(\mathcal H_A\otimes\mathcal H_A\) gives \(1/d_B\). The resulting cap applies to every AME marginal separated into blocks of at most five sites, including the three pairs in the stated partition.

For \(JK\), the complement has dimension three and is maximally mixed, so \(\operatorname{Tr}[(\rho_{JK}^{\mathsf T_K})^2]=1/3\) by purity and the Hilbert–Schmidt isometry of partial transpose. The spectral cap bounds the sum of eigenvalue magnitudes below by \(m\) times the sum of their squares, giving the trace-norm inequality.

## Coupling the complementary cubic moments

Let \(c=(123)\) act on three copies of a block. The trace of the cube of a partially transposed marginal is the contraction of three copies of the full pure density operator with the cycles \(c,c^{-1}\) on the two retained blocks and the identity on the omitted block. Transposing reverses the second cycle. Simultaneously multiplying all three labels by \(c\) preserves the expectation because the full three-copy vector is invariant under the global cycle. It rotates the labels \(1,c,c^{-1}\) among the three blocks. Exchanging copy labels reverses both nonidentity cycles. Together these operations show equality of the three cubic traces.

On \(iJ\), the complement has dimension \(m\) and is maximally mixed. Thus for \(X=X_{iJ}\), normalized trace on \(3m\) dimensions gives \(\tau(X)=\tau(X^2)=1/3\). Spectral positivity yields
\[
 0\le\tau\big[(I+X)(X-I/2)^2\big]=\tau(X^3),
 \qquad
 0\le\tau\big[X^2(I-X)\big]=1/3-\tau(X^3).
\]
Since \(\operatorname{Tr}X^3=3m\,\tau(X^3)\), these give the claimed interval and transfer it to \(JK\). Equality at the lower end forces the spectrum on \(iJ\) to lie in \(\{-1,1/2\}\); equality at the upper end forces it to lie in \(\{0,1\}\).

The same cap gives multiple-copy inequalities beyond these cubic scalars. For example, writing \(t_j=\tau(X_{AB}^j)\) with \(t_0=1\), the \(3\times3\) matrix \((t_{u+v})_{0\le u,v\le 2}\) and the \(2\times2\) matrices \((t_{u+v}\pm t_{u+v+1})_{0\le u,v\le1}\) are positive semidefinite. Their quadratic forms are traces of polynomial squares, with a weight \(I\) or \(I\pm X_{AB}\). The entries up to degree four can be expressed using copy cycles on the retained blocks and the identity on the omitted block. These constraints do not settle unrestricted existence.
