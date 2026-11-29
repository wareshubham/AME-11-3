# Exclusion of the maximal one-five-five Fourier energy

**Theorem.** Every pure AME(11,3) state has site-averaged tripartition energy \(e_{1,5,5}<3^{-11}\). In particular, the [archived count law at the upper endpoint](three_copy_tripartition_energy.md) cannot arise from a pure AME(11,3) state. The result uses the published length-eleven stabilizer-code exclusion. It applies independently of the three-copy witness used to find the archived law.

## Saturation gives local diagonal bases

Fix a labeled partition into one, five and five sites, written \(i,J,K\). Let \(L:M_3\to M_{243}\) have Choi matrix \(\rho_{iJ}\), and set \(A=243L\). Maximal mixing on \(i\) and \(J\) makes \(A\) unital and preserves normalized trace. Its adjoint \(A^*\) in the normalized Hilbert–Schmidt inner products is also unital, completely positive and preserves normalized trace. The operator \(H=A^*A\) on \(M_3\) is a positive contraction. The contraction follows from the Schwarz inequality for a unital completely positive map and normalized trace preservation.

The squared Frobenius norm of the Choi matrix of \(L\) is \(3^{-5}\), since its complement has five sites. Hence the trace of \(H\) as a linear operator on \(M_3\) is \((3\cdot243)3^{-5}=3\). From the [tripartition energy formula](three_copy_tripartition_energy.md),
\[
 \operatorname{Tr}(H^2)=(3\cdot243)^2 e(i,J,K).
\]
It follows that \(e(i,J,K)\le3^{-11}\). At equality all eigenvalues of \(H\) are zero or one, since their squares have the same sum as the eigenvalues. The fixed space of \(H\) is a unital matrix algebra. Indeed, for any fixed \(X\) the Schwarz inequalities on \(X^*X\) and \(XX^*\) are equalities by trace preservation. Such \(X\) is in the multiplicative domain, so products and adjoints of fixed elements are fixed. The algebra has dimension three in \(M_3\). It consists of the diagonal matrices in some orthonormal basis, with three rank-one projections.

For one of these projections \(P\), put \(Q=A(P)\). The inequality \(A(P)\succeq A(P)^2\) is an equality since \(P\) is fixed by \(A^*A\), so \(Q\) is a projection. The Choi identity gives
\[
 \langle\psi|P^{\mathsf T}_i Q_J|\psi\rangle
 =\operatorname{Tr}(L(P)Q)=\operatorname{tr}_{243}(Q^2).
\]
The two terms \(\|P_i^{\mathsf T}\psi\|^2\) and \(\|Q_J\psi\|^2\) have this same value by maximal mixing and normalized trace preservation. It follows that \(P_i^{\mathsf T}|\psi\rangle=Q_J|\psi\rangle\).

Now assume the average energy saturates. Since each labeled energy is at most \(3^{-11}\), each one saturates. For any six-site set \(B\) and each \(i\in B\), choose \(J=B^c\) and \(K=B\setminus\{i\}\). The projection equality implies that \(\rho_B\) commutes with each of the three rank-one projections on \(i\) in the transposed basis. To see this, multiply \(\rho\) by \(P_i^{\mathsf T}\) on either side, move the projection to \(Q_J\) using the vector equality and its adjoint, and use cyclicity of the trace on \(J\). Repeating this for each site shows that \(\rho_B\) is diagonal in a product basis on \(B\). The bases are allowed to depend on \(B\).

## Six-site diagonal supports give product constraints

The nonzero eigenvalues of \(\rho_B\) are all \(3^{-5}\), with multiplicity \(3^5\), by maximal mixing on \(B^c\). Its diagonal support in the chosen basis projects bijectively onto any five coordinates, by the maximal mixing condition there. Label the six local outcomes by \(\mathbb F_3\). The support is the graph of \(x_6=f(x_1,\ldots,x_5)\), and each one-coordinate slice of \(f\) is a permutation of \(\mathbb F_3\).

Every permutation of \(\mathbb F_3\) is affine with slope \(1\) or \(-1\). In a two-coordinate slice, two rows of different slopes would agree at one of the three column positions, contrary to the permutation property in the other coordinate. Thus the slope in each coordinate is independent of every other coordinate. The support is a single affine parity equation
\[
 \sum_{i\in B} b_i x_i=c_B,qquad b_i\ne0.
\]
If \(Z_{i,B}\) has the three ordered eigenvalues \(1,\omega,\omega^2\) in that basis, with \(\omega=e^{2\pi i/3}\), then
\[
 U_B=\omega^{-c_B}\bigotimes_{i\in B} Z_{i,B}^{b_i}
\]
fixes \(|\psi\rangle\), extending by identity elsewhere. Each local nonidentity factor has three distinct eigenvalues and order three.

## The product constraints form one Pauli stabilizer

For two distinct six-site sets \(B,B'\), the group commutator of \(U_B,U_{B'}\) fixes \(|\psi\rangle\). It acts only on \(B\cap B'\), which has at most five sites. Write \(R=B\cap B'\). If an operator \(D\) on \(R\) fixes \(|\psi\rangle\), then
\[
 0=\|(D-I)|\psi\rangle\|^2=3^{-|R|}\|D-I\|_F^2,
\]
with the last norm on \(R\). The commutator is therefore the identity. As it is a tensor product of local commutators, each of those is scalar. The local commutation phases are cube roots of unity by taking determinants.

At each site all local factors are now in a common qutrit Pauli system up to conjugation. If they commute, choose their simultaneous eigenbasis. Every nondegenerate order-three diagonal there is a phase times \(Z\) or \(Z^{-1}\). Otherwise, take a pair with a nontrivial commutation phase. In an eigenbasis of the first, the second permutes the three eigenlines cyclically. Rephasing the eigenvectors makes the pair \(Z\) and \(X\) or \(X^{-1}\), because the cyclic product of phases is one. Every other factor is a simultaneous eigenoperator of their two adjoint actions. Each joint eigenspace is a single Weyl-monomial line. The factor has order three, so its scalar multiple of that Weyl monomial is a cube-root phase.

In these local bases the \(U_B\) generate an abelian Pauli group \(G\) fixing the state, with no nonidentity scalar. Its labels form a linear space over \(\mathbb F_3\). For a subsystem \(D\) of size \(k\ge6\), denote the dimension of its group of labels supported in \(D\) by \(s_D\). The local group-average projection has rank \(3^{k-s_D}\), since nonidentity Paulis are traceless. It contains the support of \(\rho_D\), which has rank \(3^{11-k}\). Thus \(s_D\le2k-11\).

At size six the generator for that set gives equality. At size seven there are seven distinct lines from the six-subsets, so the dimension is at least three and again attains its upper bound. At every larger size, take two different subsets of size \(k-1\). Their shortened label spaces intersect in the shortened space on the intersection of size \(k-2\). Inductively their sum has dimension \(2(2k-13)-(2k-15)=2k-11\), which attains the upper bound. At size eleven the group therefore has dimension eleven and its common fixed space is one-dimensional.

The state would be locally unitarily equivalent to a Pauli stabilizer state. Every nonidentity stabilizer label has weight at least six by maximal mixing. Removing phases identifies the eleven-dimensional isotropic label space with a trace-Hermitian self-dual additive code over \(\mathrm{GF}(9)\) of distance at least six. The self-dual Singleton bound gives distance at most six, and Danielsen explicitly excludes parameters \((11,3^{11},6)\) in Section VI. This contradiction proves the strict bound. [Stabilizer reduction](stabilizer.md) · [Danielsen, Sections I–II and VI](https://arxiv.org/pdf/1106.2428#page=7)

## Archive and controls

The order-ten total of the archived law determines \(e_{1,5,5}\) through \(N_{10}=12524/19683+252e_{1,5,5}\). The [exact replay](../experiments/three_copy_tripartition_saturation.py) reconstructs the archived basis and counts labeled ten-site subsets directly. It also enumerates all twelve ternary Latin squares and verifies exact normalized channel Gram idempotence on all thirty ordered \((1,2,2)\) partitions of the five-qutrit cycle graph state. The same control has the predicted shortening dimensions at sizes three through five.

    OPENBLAS_NUM_THREADS=1 python -B experiments/three_copy_tripartition_saturation.py \
      certificates/three_copy_factorized_ppt_extension.json \
      experiments/r04s-tripartition-energy.output.json \
      --verify experiments/r04t-tripartition-saturation.output.json

The strict inequality excludes the archived law and all other laws saturating this endpoint. If the set of pure AME(11,3) states is nonempty, compactness and continuity give a positive gap below the endpoint. The proof supplies no explicit gap. Unrestricted AME(11,3) remains open.
