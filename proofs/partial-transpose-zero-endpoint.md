# Classification of the zero cubic partial-transpose endpoint

Let \(\psi\) be pure on a balanced partition \(i,J,K\) of dimensions \(3,m,m\), with all three block marginals maximally mixed. If the common [cubic partial-transpose trace](partial-transpose-cut-moments.md) is zero, then \(m=3r\) for an integer \(r\). Up to unitaries on the individual blocks, the state is the three-qutrit antisymmetric state tensored with a maximally entangled vector of rank \(r\) between \(J\) and \(K\). Conversely that product attains the zero endpoint.

## From spectral equality to a factorization

Set \(P=m\rho_{iJ}\), a rank-\(m\) projector, and let \(Z=P^{\mathsf T_i}\). Transposing on \(i\) or on \(J\) gives the same spectrum because the two results are full transposes of each other. The zero cubic endpoint forces \(\operatorname{spec}(Z)\subseteq\{-1,1/2\}\) by the positive polynomial \((I+Z)(Z-I/2)^2\). Consequently
\[
 R=\frac{I-2Z}{3}
\]
is an orthogonal projector. Its trace is \((3m-2m)/3=m/3\), and \(\operatorname{Tr}_i R=I_J/3\), since \(\operatorname{Tr}_i Z=I_J\).

Let \(r=m/3\). Choose any orthonormal basis \(u_a\) of the range of \(R\), for \(1\le a\le r\), and write \(u_a=\sum_{b=0}^2 |b\rangle_i w_{ba}\). The partial trace condition gives \(\sum_{b,a}|w_{ba}\rangle\langle w_{ba}|=I_J/3\). There are exactly \(3r=m\) vectors in this sum. Thus the square matrix with columns \(\sqrt3 w_{ba}\) is unitary. A unitary change of basis on \(J\) identifies it with \(\mathbb C^3_{J_0}\otimes\mathbb C^r_{J_1}\) and carries those columns to \(|b\rangle_{J_0}|a\rangle_{J_1}\). In this basis,
\[
 R=|\Omega_3\rangle\langle\Omega_3|_{iJ_0}\otimes I_{J_1},
 \qquad
 |\Omega_3\rangle=3^{-1/2}\sum_{b=0}^2 |bb\rangle .
\]
Partial transpose on \(i\) commutes with the basis change on \(J\). Since \((|\Omega_3\rangle\langle\Omega_3|)^{\mathsf T_i}=F_{iJ_0}/3\), the original \(P=(I-3R^{\mathsf T_i})/2\) becomes
\[
 P=\frac{I-F_{iJ_0}}{2}\otimes I_{J_1}.
\]
The three-qutrit normalized Levi-Civita tensor on \(i,J_0,K_0\) purifies \((I-F_{iJ_0})/6\). Taking its tensor product with a rank-\(r\) maximally entangled state on \(J_1,K_1\) therefore purifies \(P/m\). The purifying space is \(m\)-dimensional in both cases, so the original vector differs by a unitary on \(K\). This also verifies the converse, since the partial transpose of the antisymmetric projector has spectrum \(\{-1,1/2\}\).

## Consequences for an eleven-qutrit candidate

For AME(11,3), \(m=243\) and \(r=81\). At any labeled \(1|5|5\) partition reaching the zero cubic endpoint, every normalized postselection on the singled-out site has a flat marginal of rank \(2r=162\) on either five-site block. Indeed contraction of the normalized Levi-Civita tensor by a unit vector has two equal nonzero Schmidt coefficients after normalization. This follows for a basis vector immediately and for any vector by the covariance of the tensor under the same unitary on the three qutrits. Tensoring with the rank-\(r\) maximally entangled vector multiplies the rank by \(r\).

The fourth-moment matrix on either outer block is \(I/6\) in the normalization of the [open moment identities](partial-transpose-open-moments.md). On \(JK\), the scaled partial transpose \(m\rho_{JK}^{\mathsf T_K}\) is unitarily equivalent to the tensor product of the partially transposed three-dimensional antisymmetric projector and the swap on the two \(r\)-dimensional factors. The fourth power of the latter is identity, and tracing one qutrit from the fourth power of the former gives normalized partial trace \(I_3/6\), directly from the Bell projection expression above.

The endpoint classification constrains each labeled partition separately and applies to an unrestricted candidate if it reaches that endpoint. Simultaneous realizability of the resulting block factorizations across different partitions remains open.
