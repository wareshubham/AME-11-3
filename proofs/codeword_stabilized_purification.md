# Excluding codeword-stabilized rank-three marginals

An AME(11,3) state cannot have its rank-three ten-qutrit projector diagonal in a common eigenbasis of a maximal commuting Pauli group. This excludes the rank-three codeword-stabilized (CWS) purification ansatz, including three labels that do not form an affine line. The result also applies after local changes of basis on the ten qutrits. The proof uses the [stabilizer exclusion](stabilizer.md). For the nonbinary CWS representation, see [Chen, Zeng and Chuang](https://arxiv.org/abs/0808.3086).

## Which projectors purify to AME

Let \(P\) be an orthogonal rank-three projector on ten qutrits. Choose an orthonormal basis of its range and purify \(P/3\) with an equal-weight qutrit reference. This purification has all five-site marginals maximally mixed exactly when it satisfies both conditions:

1. \(P E P=0\) for every nonidentity ten-site Pauli label of weight at most four.
2. \(\operatorname{Tr}(P E)=0\) for every nonidentity ten-site Pauli label of weight at most five.

Indeed, a marginal containing the reference is fully mixed exactly when its off-identity Pauli coefficients on the physical sites vanish as matrices on the reference. These matrices are the compressed operators \(P E P\) in the chosen basis, up to a transpose and the common factor \(1/3\). A marginal away from the reference is taken from \(P/3\). The Pauli operators form a basis of each matrix algebra. Every smaller cut extends to a five-site cut, so the conditions cover all smaller cuts as well. They do not depend on the chosen orthonormal basis of the range.

## Replacing the third basis label

Let \(S\) be a maximal commuting Pauli subgroup of order \(3^{10}\) with no nontrivial scalars. Its simultaneous eigenspaces are one-dimensional and indexed by its \(3^{10}\) characters. Diagonality of \(P\) means its range consists of three distinct eigencharacters, say \(\chi_0,\chi_1,\chi_2\). A Pauli \(E\) shifts every eigencharacter by the same character \(d_E\), its commutation character on \(S\). The shift is trivial precisely when the phase-free label of \(E\) lies in \(S\), because the symplectic orthogonal of a maximal isotropic Pauli label space is itself.

Put \(d=\chi_1/\chi_0\), which is nontrivial. Replace the third character by \(\chi_0d^2\), keeping the first two. We check the two conditions on the new projector:

- Condition 1 for the original projector excludes every nonidentity element of \(S\) of weight at most four, since such an element has a nonzero eigenvalue on each selected vector. It also excludes shifts \(d\) and \(d^{-1}\) for all weight-at-most-four Paulis, since either shift would connect the first two vectors. The three characters on the replacement line have only these two nontrivial pair differences, so all such compressed Pauli matrices still vanish.
- A Pauli with nontrivial shift has zero diagonal on the entire eigenbasis, so condition 2 is automatic for it. For a nonidentity \(s\in S\) of weight at most five, the three original eigenvalues sum to zero. Three cube roots of unity sum to zero exactly when all three are distinct. In particular, the values of \(\chi_0\) and \(\chi_1\) differ on \(s\). The three replacement values \(\chi_0(s)d(s)^j\), for \(j=0,1,2\), therefore also sum to zero.

The [Lean lemmas](../formalization/Ame11_3/CodewordStabilized.lean) check the finite affine-line step in additive ternary notation. The passage from Pauli compressions to these label conditions is the argument above.

## The replacement has a stabilizer purification

The three characters on the replacement line agree on \(\ker d\), so their joint span is one simultaneous eigenspace of this rank-nine Pauli subgroup. Choose a physical Pauli \(T\) whose commutation character on \(S\) is \(d\), which exists by the nondegeneracy of the Pauli symplectic pairing. Choose its phase so that \(T^3=I\). If \(|\chi_0\rangle\) is the first basis vector, we may take the other two as \(T|\chi_0\rangle\) and \(T^2|\chi_0\rangle\).

Choose \(s\in S\) with \(d(s)=\omega\), and multiply it by a scalar phase so it acts as \(1\) on \(|\chi_0\rangle\). The purification is stabilized by the nine physical generators of \(\ker d\), with their phases adjusted to the common eigenvalues, and by \(X_R\otimes T\) and \(Z_R^{-1}\otimes s\). These eleven Pauli generators are independent, since the last two have independent labels on the reference. Thus it is a stabilizer state on eleven qutrits. The preceding conditions would make it AME, contradicting the stabilizer exclusion.

## Purity consequence for this ansatz

Every purification of a rank-three stabilizer-diagonal projector has some five-site marginal of purity at least \(5/729\).

If condition 1 fails, enlarge the support of a failing Pauli \(E\) to four physical sites \(U\) and include the reference. The compression \(P E P\) is a truncated monomial matrix in the selected eigenbasis, with nonzero entries of modulus one. The Hilbert–Schmidt squared norm of the corresponding Pauli coefficient on the reference is at least \(1/9\). The inverse Pauli gives another such coefficient, distinct up to phase in dimension three. Pauli orthogonality, including the identity coefficient on the maximally mixed reference, gives purity at least \(1/243+2/(9\cdot81)=5/729\).

If condition 2 fails, a failing Pauli belongs to the phase-free group \(S\), and its expectation in \(P/3\) is a nonzero average of three cube roots, up to a common phase. Its squared modulus is at least \(1/3\). It and its inverse give, on an enclosing physical five-site cut, purity at least \(1/243+2/(3\cdot243)=5/729\). At least one condition must fail by the exclusion above. All purifications differ by a unitary on the reference, which preserves cut purities.

## Comparison with listed ten-qutrit codes

Grassl's table lists distance 4 as both bounds for \([[10,2]]_3\), and lists a \([[10,1,5]]_3\) construction. The displayed rank-three construction includes a weight-one stabilizer, so it fails condition 1 even though its logical distance is five. This checks the particular listed construction and does not exclude general nonadditive, non-CWS rank-three projectors. [Rank-nine code table](https://www.codetables.de/QECC/QECC.php?k=2&n=10&q=9), [Rank-three construction](https://www.codetables.de/QECC/QECC.php?k=1&n=10&q=9)
