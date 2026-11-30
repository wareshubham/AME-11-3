# An explicit gap below the one-five-five Fourier endpoint

**Theorem.** For every pure AME(11,3) state, its site-averaged tripartition energy satisfies
\[
 e_{1,5,5}<3^{-11}-10^{-40}.
\]
The proof uses the [published stabilizer distance exclusion](stabilizer.md). The gap is in the squared Frobenius normalization of the [tripartition energy](three_copy_tripartition_energy.md).

Write \(e(i,J,K)\) for the labeled energy on the partition of sizes \((1,5,5)\). As in the [endpoint proof](three_copy_tripartition_saturation.md), the normalized-trace channel \(A=243L\) has Choi map \(L\) given by \(\rho_{iJ}\). The linear operator \(H=A^*A\) on \(M_3\) is Hermiticity preserving and is a positive contraction in the normalized Hilbert–Schmidt inner product. It fixes the identity. Its trace is three, and the defect
\[
 \delta(i,J,K)=3-\operatorname{Tr}(H^2)=3^{12}(3^{-11}-e(i,J,K))
\]
is nonnegative. There are \(11\binom{10}{5}=2772\) labeled choices with the two five-site blocks ordered. If the average deficit is at most \(10^{-40}\), every labeled channel has defect at most \(\delta=10^{-30}\), because \(2772\cdot3^{12}\cdot10^{-40}<10^{-30}\). The following argument works with any common defect upper bound \(0\le\delta\le10^{-30}\).

Use \(\|\cdot\|\) for the operator norm, \(\|\cdot\|_F\) for the unnormalized Frobenius norm, and \(\|\cdot\|_1\) for the trace norm.

## Near-isometric observables and approximate transfer

For an eigenvalue \(0\le\lambda\le1\) of \(H\),
\[
 \min(\lambda,1-\lambda)\le2\lambda(1-\lambda).
\]
Thus the sum of the distances to the nearer endpoint is at most \(2\delta\). Since \(\operatorname{Tr} H=3\), exactly three eigenvalues exceed \(1/2\). That spectral space contains the identity and two Frobenius-orthonormal, traceless Hermitian matrices \(X,Y\). Hermiticity preservation and self-adjointness allow this choice of Hermitian basis. The restriction of \(I-H\) to the space is bounded by \(2\delta I\).

In the real span of \(X,Y\), there is a Hermitian matrix \(Z\) with \(\|Z\|_F\le\sqrt{2}\) and all eigenvalue gaps at least \(1/100\). To see this, use \(X\) or \(Y\) if its gaps qualify. Otherwise each has an adjacent pair of eigenvalues at distance less than \(1/100\). Average that pair and renormalize to Frobenius norm one. Each change has norm at most \(2/100\) and produces a matrix of the form \(\pm(I-3P)/\sqrt{6}\) for a rank-one projection \(P\). Denote the two resulting projections by \(P,Q\). Near orthogonality gives
\[
 \left|(3\operatorname{Tr}(PQ)-1)/2\right|\le4/100.
\]
In particular \(1/2\le\sqrt{\operatorname{Tr}(PQ)}\le2/3\). The eigenvalues of \(P+Q\) are zero and \(1\pm\sqrt{\operatorname{Tr}(PQ)}\). Choose signs on \(X,Y\) to approximate the sum \((2I-3P-3Q)/\sqrt{6}\). This sum has gaps at least \(1/3\), and the operator norm perturbation is at most \(4/100\), so the new gaps are at least \(1/100\).

The Choi identity and maximal mixing give
\[
 \|(Z_i^{\mathsf T}-A(Z)_J)\psi\|^2
 =\tfrac13\operatorname{Tr}(Z^2)-\tfrac1{243}\operatorname{Tr}(A(Z)^2)
 \le 2\delta.
\]
For each eigenvalue \(\lambda_p\) of \(Z\), let \(p_p(x)=(x-\lambda_q)(x-\lambda_r)/((\lambda_p-\lambda_q)(\lambda_p-\lambda_r))\), with \(q,r\) the other indices. Applying \(p_p\) to \(Z\) gives a rank-one projection \(P_p\). Set \(Q_p=p_p(A(Z))\), which is Hermitian. The operators \(Z_i^{\mathsf T}\) and \(A(Z)_J\) commute because they act on disjoint blocks, and each has norm at most two, by unital positivity for the latter. Factoring the difference of the two quadratic polynomials gives
\[
 \|(P_p^{\mathsf T}{}_i-Q_p{}_J)\psi\|
 \le 8\cdot 10^4\sqrt{2\delta}
 \le 2\cdot10^5\sqrt\delta.
\]
Here eight bounds the norm of the sum of the two arguments minus \((\lambda_q+\lambda_r)I\).

## Approximate diagonal marginals give exact parity supports

Fix a six-site set \(B\). For each \(i\in B\), apply the preceding transfer with \(J=B^c\), using its resulting local basis. If \(v=(P_i^{\mathsf T}-Q_J)\psi\), then \([P_i^{\mathsf T},\rho_B]\) is the partial trace of \(|v\rangle\langle\psi|-|\psi\rangle\langle v|\); the two \(Q_J\) terms cancel under that trace. Its trace norm is at most \(2\|v\|\). Since \(\rho_B-\sum_p P_p^{\mathsf T}{}_i\rho_B P_p^{\mathsf T}{}_i=\sum_p P_p^{\mathsf T}{}_i[P_p^{\mathsf T}{}_i,\rho_B]\), dephasing one site changes the matrix by at most \(6(2\cdot10^5\sqrt\delta)\) in trace norm. Contractivity of dephasing and a telescope over the six sites give a product-diagonal matrix \(D_B\) with
\[
 \|\rho_B-D_B\|_1\le\eta=10^7\sqrt\delta.
\]

Write \(\rho_B=P_B/243\) for a rank-243 orthogonal projector, as follows by purity and the maximally mixed complement. By eigenvalue perturbation, exactly 243 entries of \(D_B\) are within \(\eta\) of \(1/243\) and the others are within \(\eta\) of zero. The ranges are disjoint because \(3\eta<1/243\). Product dephasing preserves each maximally mixed five-site marginal. Fixing the outcomes on any five sites therefore leaves three diagonal entries summing to \(1/243\). If \(m\) of them are among the larger entries, then \(|m-1|/243\le3\eta<1/243\), so \(m=1\).

The larger-entry support is thus an exact ternary index-one array of strength five. By the [ternary slice argument](three_copy_tripartition_saturation.md#six-site-diagonal-supports-give-product-constraints), this support is one affine parity equation with all six coefficients nonzero. Let \(P'_B\) be its diagonal projector. The matrix \(P'_B/243\) minimizes the Frobenius distance to \(D_B\) among rescaled rank-243 projectors. Expanding the distance reduces this to maximizing \(\operatorname{Tr}(D_B P'_B)\), which selects the largest 243 diagonal entries. Therefore \(\|P_B-P'_B\|_F\le486\eta\). The probability outside the support is
\[
 \operatorname{Tr}((I-P'_B)\rho_B)
 =\frac{\|P_B-P'_B\|_F^2}{486}
 \le486\eta^2.
\]
Take \(U_B\) as the product of the six order-three local phase operators for this affine equation, including the scalar phase for its right-hand side. Every nonidentity local factor has the three distinct cube roots of unity as eigenvalues. Its \(+1\) eigenspace on \(B\) is the parity support, so
\[
 \|(U_B-I)\psi\|\le\sqrt{1458}\,\eta\le\epsilon=4\cdot10^8\sqrt\delta.
\]

## Simultaneous rounding to Pauli operators

The commutator of any two distinct \(U_B,U_{B'}\) changes \(\psi\) by at most \(4\epsilon\), by telescoping the four unitary actions. It is supported on \(R=B\cap B'\) of size at most five. Maximal mixing there bounds its distance from the identity in operator norm by \(4\sqrt{3^{|R|}}\epsilon\le64\epsilon\).

This commutator on \(R\) is a tensor product of local commutators. Fix eigenvalues of all but one factor. Varying the remaining factor shows that its eigenvalues are pairwise within \(128\epsilon\). Each local commutator has determinant one, so for any chosen eigenvalue \(z\) there is \(|z^3-1|\le256\epsilon\), by comparing the product with \(z^3\). For a unit complex number \(z\), its distance to the nearest cube root is at most \(|z^3-1|\). This follows by reducing its argument to \([-\pi/3,\pi/3]\) and comparing the two chord lengths. Hence every pair of local factors \(V,W\) on one site satisfies
\[
 \|VW-\omega^q WV\|\le\mu=400\epsilon
\]
for some \(q\in\mathbb F_3\).

We give the simultaneous rounding argument on one site. Conjugate one factor to \(Z=\operatorname{diag}(1,\omega,\omega^2)\). If all pairs have phase zero, discard the off-diagonal entries of each factor \(W\). Their Frobenius norm is at most \(\mu\), because each off-diagonal entry in \([Z,W]\) is multiplied by a gap of modulus \(\sqrt3\), and \(\|[Z,W]\|_F\le\sqrt3\mu\). Each diagonal entry of \(W\) is within \(\mu\) of one of its eigenvalues, by evaluating the residual on a standard basis vector and using normality. Rounding all entries to these roots gives a diagonal within \(2\mu\) of \(W\). It still has distinct roots. A missing root would put the rounded diagonal at distance at least \(\sqrt3\) from \(W\) by testing the missing eigenvector of \(W\). The rounded diagonal is thus a cube-root phase times \(Z\) or \(Z^{-1}\).

If some pair has nontrivial phase, choose that pair with first factor \(Z\) and second factor \(V\). Retaining the entries of \(V\) with the corresponding shift removes at most \(\mu\) in Frobenius norm by the same gap argument. Normalizing the three retained entries to unit modulus costs at most another \(\mu\) in operator norm, since the retained matrix is within \(\mu\) of a unitary. The resulting shift has cube \(\gamma I\) with \(|\gamma-1|\le6\mu\), since \(V^3=I\). Multiplying by the cube root of \(\gamma^{-1}\) closest to one costs at most \(6\mu\). A diagonal rephasing of the site basis makes this exact order-three shift \(X\) or \(X^{-1}\), while leaving \(Z\) fixed.

Each original factor \(W\) approximately commutes projectively with these two exact Weyl generators, with errors at most \(\mu\) and \(17\mu\), respectively. The two Hilbert–Schmidt adjoint actions commute, and their eigenvalues are separated by \(\sqrt3\). Projection onto the indicated joint eigenspace removes at most \(18\mu\) in Frobenius norm. The eigenspace is a single Weyl-monomial line, so \(W\) lies within \(18\mu\) of \(cM\) for a scalar \(c\) and a Weyl monomial \(M\). Normalizing the scalar to modulus one costs at most another \(18\mu\) in operator norm. Both \(W\) and \(M\) have cube equal to the identity, so the normalized scalar's cube is within \(108\mu\) of one. Rounding that scalar to the nearest cube root gives a Pauli within \(144\mu\) of \(W\).

These steps apply since \(\mu\le1.6\cdot10^{-4}\). The rounded factors are nonidentity up to phase, because a scalar cube root is at distance at least \(\sqrt3\) from a matrix with the three distinct cube roots as eigenvalues. In a common basis at each site, all local factors have thus been rounded within \(150\mu\) to Paulis with their original supports. Let \(S_B\) be the resulting six-site Pauli including the original scalar. Telescoping the six factors gives
\[
 \|(S_B-I)\psi\|\le\epsilon+900\mu
 \le4\cdot10^5\epsilon\le\xi=2\cdot10^{14}\sqrt\delta\le 1/5.
\]

## Exact stabilizer contradiction

Two rounded Paulis must commute. Their commutator is a scalar cube root, and its change to \(\psi\) is at most \(4\xi<\sqrt3\). Choose an independent subset of their symplectic labels. There are at most eleven generators since their labels commute. Their exact common \(+1\) projector \(\Pi\) has
\[
 \langle\psi|\Pi|\psi\rangle\ge1-11\xi^2/3>1/3.
\]
This uses the union bound for their commuting projections, each of which has failure probability at most \(\xi^2/3\). Every other \(S_B\) belongs to the group generated by the chosen operators. If it differed by a nontrivial scalar from the group element with its label, its defect squared would be at least \(3\langle\Pi\rangle>\xi^2\), a contradiction.

The shortening ranks satisfy the same bounds as in the [exact endpoint](three_copy_tripartition_saturation.md#the-product-constraints-form-one-pauli-stabilizer). For a \(k\)-site set \(D\) with \(k\ge6\), let \(s_D\) be the rank of the subgroup supported in \(D\). Its local fixed projector has rank \(3^{k-s_D}\). Since its expectation is at least \(\langle\Pi\rangle\) and \(\rho_D\preceq 3^{-(11-k)}I\), it follows that \(3^{2k-11-s_D}>1/3\), so \(s_D\le2k-11\). One distinct weight-six label per six-set gives equality at size six. Seven lines require dimension at least three at size seven. The dimension of the sum of the shortened label spaces on two distinct \((k-1)\)-subsets of \(D\) is \(2(2k-13)-(2k-15)=2k-11\), giving equality by induction up to eleven sites.

The full isotropic dimension is eleven. Danielsen's classification gives a nonidentity label of weight at most five in the group. Its \(+1\) projector has expectation exactly \(1/3\) by maximal mixing on its support, and contains the range of \(\Pi\), a contradiction. Thus the assumed average deficit at most \(10^{-40}\) is impossible.

## Scope

The proof yields an explicit separation from the archived endpoint and excludes every law in the stated interval for a pure AME state. The bound is conservative. Unrestricted AME(11,3) remains open. [Endpoint reduction](three_copy_tripartition_saturation.md) · [Danielsen, Section VI](https://arxiv.org/pdf/1106.2428#page=7)

## Exact count-law trial

The [bounded trial](../experiments/three_copy_tripartition_gap.py) replays 16 rational comparisons in the proof. It then adds the proved bound to the cumulative count model and uses a larger trial deficit of \(3^{-11}/1024\) to select a law farther below the endpoint. This trial deficit is a search parameter. The theorem gives the gap of \(10^{-40}\).

The archived law fails both bounds at the endpoint. The trial recovers a basis with 1,371 mass columns and an exact replacement law for the same archived three-copy witness. Its energy is \(341/60466176\), with deficit \(1/181398528\). An independent replay reconstructs both energies by counting labeled ten-site subsets and checks all inherited and new inequalities. [Exact basis](../experiments/r04u-tripartition-gap.output.json) · [Bounded trial and replay log](../results/experiments.jsonl)

    OPENBLAS_NUM_THREADS=1 python -B experiments/three_copy_tripartition_gap.py \
      certificates/three_copy_factorized_ppt_extension.json \
      experiments/r04s-tripartition-energy.output.json \
      --verify experiments/r04u-tripartition-gap.output.json
