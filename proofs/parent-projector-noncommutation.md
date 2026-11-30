# A noncommuting pair of six-site marginal projectors

**Claim.** For any hypothetical pure AME(11,3), there are two six-site marginal projectors whose supports intersect in exactly one site and whose lifts to all eleven sites do not commute. In fact, for a labeled partition \(i,J,K\) into blocks of sizes \(1,5,5\), the two lifts commute exactly when the labeled tripartition energy reaches \(3^{-11}\).

Write \(P_{iJ}=243\rho_{iJ}\) and \(P_{iK}=243\rho_{iK}\), with identities on omitted sites understood. Both are orthogonal projectors by the flat Schmidt spectrum. They obey \(\operatorname{Tr}_i P_{iJ}=I_J\) and \(\operatorname{Tr}_i P_{iK}=I_K\).

## Commutation forces diagonality on the shared site

Expand \(P_{iJ}=\sum_a A_a\otimes E_a\) and \(P_{iK}=\sum_b B_b\otimes F_b\) in Hermitian operator bases on \(J,K\), respectively. The coefficients on \(i\) are Hermitian. If the lifts commute, linear independence of the products \(E_a\otimes F_b\) gives \([A_a,B_b]=0\) for every \(a,b\). Hence the unital matrix algebras generated on \(i\) by the two coefficient families commute. On either side the algebra is nonscalar: if \(P_{iJ}=I_i\otimes R\), then \(3R=I_J\) would make \(P_{iJ}=I_{iJ}/3\), contrary to idempotence. The same applies to \(P_{iK}\).

A noncommutative unital *-subalgebra of \(M_3\) has commutative commutant. Indeed the finite-dimensional decomposition into matrix blocks with multiplicities gives only \(M_3\) or \(M_2\oplus\mathbb C\) for its noncommutative possibilities, up to unitary conjugation. Thus at least one of the two algebras is commutative and its projector is diagonal on \(i\) in an orthonormal basis, say
\[
P_{iJ}=\sum_{a=0}^2 |a\rangle\langle a|_i\otimes R_a .
\]
Each \(R_a\) is a projector and their sum is \(I_J\). They are pairwise orthogonal, since a vector in the range of any one already attains the entire expectation of the sum from that projector. The relation \(P_{iJ}\psi=\psi\) implies \((|a\rangle\langle a|_i-R_a)\psi=0\). Using this relation and its adjoint when taking the partial trace over \(J\) shows that \(\rho_{iK}\) commutes with \(|a\rangle\langle a|_i\): the two resulting terms agree by cyclicity on \(J\). Thus both projectors are diagonal in the same basis on \(i\). Conversely, this shared-site diagonality makes the two lifts commute, as their other supports are disjoint.

## Identification with the Fourier endpoint

For the [tripartition energy](https://github.com/wareshubham/AME-11-3/blob/research/ame-tripartition-saturation/proofs/three_copy_tripartition_saturation.md), use the channel \(A:M_3\to M_{243}\) with Choi matrix \(P_{iJ}\) and normalized Hilbert–Schmidt inner products. If \(P_{iJ}\) is diagonal on \(i\), the channel sends the three diagonal matrix units to \(R_0,R_1,R_2\) and annihilates the six off-diagonal ones in that basis. The ranks of the three projectors are 81 by maximal mixing on \(i\), so the channel is isometric on the diagonal subspace. Hence \(A^*A\) is an orthogonal projector of rank three and the labeled energy \(\operatorname{Tr}((A^*A)^2)/3^{12}\) is \(3^{-11}\).

For the reverse implication, the linked endpoint analysis shows that \(A^*A\) is a positive contraction of trace three and that at the endpoint its fixed algebra is diagonal in some basis, with rank-one projections \(P_a\). Its kernel is the orthogonal complement of that algebra, and \(\ker(A^*A)=\ker A\). Therefore \(A\) vanishes on the six off-diagonal matrix units in that basis. In the conjugate basis on the Choi input site, \(P_{iJ}\) is diagonal. The transfer argument above then makes \(P_{iK}\) diagonal in that basis as well.

If every pair with a one-site overlap commuted, every labeled energy would equal \(3^{-11}\). This contradicts the strict site-averaged bound in the linked endpoint analysis, which uses the published stabilizer distance exclusion. Thus the obstruction applies to the actual lifted marginal projectors of any hypothetical pure AME(11,3). It leaves parent Hamiltonians with noncommuting terms in play.
