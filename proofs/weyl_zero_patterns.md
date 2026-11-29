# Linear feasibility and a probability bound for Weyl zeros

This note concerns pure two-qutrit inputs to the [eleven-qutrit Clifford reduction](two_logical_qutrits.md). A candidate input in that reduction must have a zero Weyl expectation on at least one projective ray in each of the 40 commuting planes. Write \(t_r=|\langle W_r\rangle|^2\) for each of the 40 rays.

## The linear identities admit a covering zero set

The equations \(\sum_r t_r=4\) and \(\sum_{r\perp v}t_r-3t_v=1\), together with \(0\le t_r\le1\), allow a zero in every commuting plane. To see this, take a nondegenerate symplectic two-dimensional subspace \(U\subset\mathbb F_3^4\) and its orthogonal complement \(U^\perp\). Put \(t_r=1/2\) on the four projective directions of each subspace and zero elsewhere.

A ray in this support is perpendicular to itself and the four rays in the complementary subspace, giving \(\sum_{r\perp v}t_r-3t_v=5/2-3/2=1\). A ray outside the support has a nonzero component in each summand. It is perpendicular to one supported ray from each summand, giving \(1/2+1/2=1\). A commuting plane contains at most one ray from each nondegenerate summand, so it meets the zero set.

The [rational certificate](../certificates/weyl_zero_patterns.json) uses the two summands with ray lists \([4,15,20,35]\) and \([5,10,24,34]\) in [the Lean ordering](../formalization/Ame11_3/TwoQutritWeyl.lean). [Lean](../formalization/Ame11_3/WeylZeroPatterns.lean) checks the equations and plane hits with integer weights in units of one half. The experimental script also ran 2,400 bounded numerical starts over real, complex, and parity-restricted inputs. It found no candidate with zero on every plane. This search gives no pure-state exclusion.

## A covering zero set bounds every Weyl outcome by one half

**Proposition.** Suppose a pure two-qutrit state has a zero Weyl expectation on every commuting plane. For each nontrivial Weyl measurement of the state, all three outcome probabilities are at most \(1/2\). Consequently \(t_r\le1/4\) for every ray.

For a fixed nonzero ray choose symplectic coordinates identifying it with \(Z\otimes I\). A Clifford can implement the symplectic coordinate change and permute the planes. With phases chosen so that the measurement eigenvalues are \(1,\omega,\omega^2\), write the normalized state as
\[
|\psi\rangle = \sum_{j=0}^2 \sqrt{p_j}\,|j\rangle|\phi_j\rangle,
\]
where each \(\phi_j\) is normalized. If \(p_j=0\), choose any normalized vector for that sector. If \(\langle Z\otimes I\rangle=0\), all three probabilities are \(1/3\).

Otherwise, choose one Weyl representative \(W_w\) for each of the four nonzero projective Weyl directions on the second qutrit. In the plane spanned by \(Z\otimes I\) and \(I\otimes W_w\), the other three projective directions are represented by \(Z^k\otimes W_w\) for \(k=0,1,2\). Their expectations are the three Fourier coefficients
\[
\sum_{j=0}^2\omega^{jk} p_j \langle\phi_j|W_w|\phi_j\rangle.
\]
At least one coefficient is zero for every \(w\). Set \(b_j(w)=|\langle\phi_j|W_w|\phi_j\rangle|\). The triangle inequality on that zero coefficient gives \(p_j b_j(w)\le\sum_{i\ne j}p_i b_i(w)\) for every \(j,w\). By one-qutrit purity and Weyl orthogonality, \(\sum_w b_j(w)^2=1\) in each sector. Taking Euclidean norms over the four directions and applying the triangle inequality yields \(p_j\le\sum_{i\ne j}p_i=1-p_j\).

Finally,
\[
|\langle Z\otimes I\rangle|^2 =
\frac{3\sum_j p_j^2-1}{2}
\le \frac14
\]
because \(p_j^2\le p_j/2\). Lean verifies the finite norm inequality and this probability-to-expectation bound. The Weyl-coordinate change, Fourier expansion, and quantum purity step are in this proof.

The same argument is quantitative. For a chosen sector of probability \(p>1/2\), let \(e_w\) be the smallest modulus among the three Fourier coefficients associated with \(w\). The pointwise triangle inequality with this coefficient as a residual gives \(p\le (1-p)+(\sum_w e_w^2)^{1/2}\), so at least one \(e_w\ge(2p-1)/2\). Rotating the \(Z\)-expectation by the sector eigenvalue gives real part \((3p-1)/2\), which is at least the same bound. Therefore that plane has every expectation of modulus at least \((2p-1)/2\). The [physical purity argument](two_logical_qutrits.md) then gives an eleven-qutrit worst five-site purity of at least \(\bigl(1+(2p-1)^2/2\bigr)/243\) for any Clifford encoder in the family.

The probability cap excludes the rational witness above. The [joint probability follow-up](two_logical_qutrits_joint_caps.md) shows that the individual cap still permits a rational witness and gives an exact exclusion after adding joint probability bounds.
