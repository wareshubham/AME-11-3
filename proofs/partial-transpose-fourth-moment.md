# An exact fourth partial-transpose moment for a five-five cut

In a balanced pure tripartition \(i,J,K\) of dimensions \(3,m,m\), all three block marginals are maximally mixed. Put \(X=m\rho_{JK}^{\mathsf T_K}\), and let \(\Gamma\) be the Choi Gram on the shared qutrit in the [commutator analysis](parent-commutator-energy.md). Then
\[
 \tau_{m^2}(X^4)=\frac{\operatorname{Tr}(\Gamma^2)}9.
\]
Here \(\tau_{m^2}\) is normalized trace on the outer pair and \(\operatorname{Tr}\) on the right is the ordinary trace on the nine-dimensional operator space. For AME(11,3), \(m=243\) and this identifies a fourth-copy moment on each labeled \(5|5\) cut with the corresponding three-copy Fourier energy of its \(1|5|5\) partition.

Let \(c=(1234)\) act on four copies. The unscaled fourth partial-transpose moment contracts the permutations \((1,c,c^{-1})\) on \(i,J,K\), respectively. Multiply these labels by the global cycle \(c\), which fixes the pure tensor power. The result has labels \((c,c^2,1)\). After tracing out \(K\), only \(\rho_{iJ}^{\otimes4}\) is needed.

Write \(\rho_{iJ}=(3m)^{-1}\sum_{a=0}^8Y_a\otimes A_a\) as in the [commutator analysis](parent-commutator-energy.md#two-exact-local-operator-identities), with \(Y_0=I\), \(A_0=I\), \(\lambda_0=1\) and \(\tau_m(A_aA_b)=\lambda_a\delta_{ab}\). The double transposition \(c^2=(13)(24)\) on \(J\) leaves the alternating sequence of indices \(a,b,a,b\). Therefore
\[
 \operatorname{Tr}[(\rho_{JK}^{\mathsf T_K})^4]
 =\frac{1}{27m^2}
   \tau_3\!\left(\sum_{a,b=0}^8\lambda_a\lambda_bY_aY_bY_aY_b\right).
\]
The term \(a=b=0\) gives \(I\). The terms with exactly one zero index give \(2\sum_{a=1}^8\lambda_aY_a^2=4I\). For the remaining terms, the qutrit Cayley–Hamilton identity in the linked analysis gives \(-2I+3\sum_{a=1}^8\lambda_a^2 Y_a^2\). Taking the normalized trace thus gives \(3(1+\sum_{a=1}^8\lambda_a^2)=3\operatorname{Tr}(\Gamma^2)\). Rescaling the partial transpose and using normalized trace on \(JK\) proves the stated identity.

## Consequences for unrestricted AME candidates

With \(e(i,J,K)=3^{-12}\operatorname{Tr}(\Gamma^2)\), the identity gives \(\tau_{m^2}(X^4)=3^{10}e(i,J,K)\). It fixes an entry of the [partial-transpose moment matrix](partial-transpose-cut-moments.md) in terms of a lower-copy variable, before any averaging over sites.

It also sharpens the trace-norm lower bound as a function of the labeled Fourier energy. Hölder interpolation gives \((\tau X^2)^3\le(\tau|X|)^2\tau X^4\). Since \(\tau X^2=1/3\), this yields
\[
 \|\rho_{JK}^{\mathsf T_K}\|_1\ge\frac{m}{\sqrt{3\operatorname{Tr}(\Gamma^2)}}.
\]
The bound is strictly greater than \(m/3\) whenever the two overlapping parent projections fail to commute, because that is precisely when \(\operatorname{Tr}(\Gamma^2)<3\). Consequently every hypothetical AME(11,3) has at least one pair of disjoint five-site sets for which the reduced partial transpose has trace norm strictly greater than 81. This follows from the [noncommutation theorem](parent-projector-noncommutation.md).

Exact integer tensor contractions on the three-qutrit GHZ and antisymmetric states give normalized fourth moments \(1/3\) and \(1/6\), respectively. A balanced \(3|4|4\) control whose flag slices are the diagonal matrices \(I_4,\operatorname{diag}(1,1,-1,-1),\operatorname{diag}(1,-1,1,-1)\), divided by \(\sqrt{12}\), gives \(7/27\). In each control direct partial transpose agrees with contraction of the Choi Gram. These controls check the normalizations independently of the copy-permutation derivation.
