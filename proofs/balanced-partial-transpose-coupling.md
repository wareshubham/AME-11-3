# Coupling the balanced-cut fourth moments to the cubic endpoint

For a balanced pure tripartition \(i,J,K\) of dimensions \(3,m,m\), all three block marginals are maximally mixed. Write \(P=m\rho_{iJ}\), \(Z=P^{\mathsf T_i}\), and \(\varepsilon=\tau_{3m}(Z^3)\). Use \(u=\tau_{3m}(Z^4)\) for the small-cut fourth moment and \(v=\tau_{m^2}[(m\rho_{JK}^{\mathsf T_K})^4]\) for the outer-cut fourth moment.

## A linear bound between cuts

For the common [complementary Choi Gram](parent-commutator-energy.md), let \(G\) be its traceless eight-dimensional restriction. Its eigenvalues lie in \([0,1]\) and its trace is two. The [outer fourth-moment identity](partial-transpose-fourth-moment.md) gives
\[
 v-\frac16=\frac19\left\|G-\frac14 I\right\|_{\mathrm{HS}}^2 .
\]
This follows by expanding the squared norm and using \(\operatorname{Tr}G=2\). In particular \(1/6\le v\le1/3\).

For \(3\mid m\) and \(\varepsilon<3/(16m)\), the [cubic endpoint stability argument](partial-transpose-zero-stability.md#rounding-the-range-to-a-maximally-entangled-factor) constructs an antisymmetric-factor projector \(P_0\) with
\[
 \|P-P_0\|_{\rm F}\le 2(1+3\sqrt2)\sqrt{m\varepsilon}.
\]
The Frobenius norm here is unnormalized. Let \(A,A_0\) be the Choi maps of \(P,P_0\), regarded as operators between matrix Hilbert spaces with normalized traces. Both fix identity and preserve normalized trace. The traceless part of the antisymmetric map is a transpose times \(-1/2\), tensored with identity on the multiplicity factor. Its operator norm is \(1/2\) and its Gram is \(I/4\). The traceless part of \(A\) has norm at most one by Schwarz. Expanding \(A^*A-A_0^*A_0=A^*(A-A_0)+(A-A_0)^*A_0\) on this subspace gives
\[
 \left\|G-\frac14 I\right\|_{\mathrm{HS}}\le\frac32\|A-A_0\|_{\mathrm{HS}}.
\]
A normalized Hilbert–Schmidt orthonormal input basis \(X_a\) gives the expansion \(P-P_0=\frac13\sum_a X_a^{\mathsf T}\otimes(A-A_0)(X_a)\). Hence \(\|A-A_0\|_{\mathrm{HS}}^2=(3/m)\|P-P_0\|_{\rm F}^2\). Substitution yields \(v-1/6\le (57+18\sqrt2)\varepsilon\) below the stated threshold.

At \(m=243\), above that threshold the trivial bound \(v-1/6\le1/6\) gives \(v-1/6\le216\varepsilon\). The small-deficit coefficient is less than 83. Both ranges therefore satisfy the rational affine inequality
\[
  \frac16\le v\le\frac16+216\varepsilon .
\]
Its necessity is pointwise for labeled balanced cuts, so it remains necessary after site averaging.

For comparison, the small-cut Hankel and \(1-Z^2\) localizing tests give
\[
 \frac16-\varepsilon+\frac92\varepsilon^2
 \ \le\ u\
 \le\frac16+\varepsilon-\frac32\varepsilon^2 .
\]
For the lower bound apply Cauchy–Schwarz to \(Z-I/3\) and \((I+Z)(Z-I/2)\). The latter has zero mean, squared mean norm \(u+\varepsilon-1/6\), and inner product \(\varepsilon\) with \(Z-I/3\). For the upper bound apply Cauchy–Schwarz with weight \(I-Z^2\) to \(I,Z\), using \(\tau(Z)=\tau(Z^2)=1/3\).

## A physical control on one balanced partition

Split each outer block into orthogonal summands of dimensions 162 and 81. On the first pair of summands take a normalized three-qutrit GHZ state times a rank-54 maximally entangled vector. On the second pair take the normalized three-qutrit antisymmetric state times a rank-27 maximally entangled vector. Superpose these two orthogonal pure vectors with coefficients \(\sqrt{2/3}\) and \(\sqrt{1/3}\). Both outer marginals are \(I_{243}/243\), and the singled-out qutrit marginal is \(I_3/3\). The two components have orthogonal supports on each outer block, so the six-site marginal has no cross term and its scaled partial transpose is their direct sum.

The small-cut moments are \(\varepsilon=2/9\) and \(u=5/18\), by the spectra of the two components. The common traceless Gram is \(\frac23 D+\frac1{12}I\), where \(D\) projects onto the two-dimensional diagonal space of the GHZ basis. The eigenvalues are \(3/4\) twice and \(1/12\) six times. Thus \(\operatorname{Tr}\Gamma^2=13/6\) and \(v=13/54\). This control realizes both families of operator-valued partial-transpose identities on a balanced partition and has strictly positive Choi Gram deficit \(3-\operatorname{Tr}\Gamma^2=5/6\). Its construction uses block unitaries and establishes flatness of the three blocks.
