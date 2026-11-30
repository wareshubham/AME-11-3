# Site permutation symmetries of support at most six

**Claim.** A hypothetical pure AME(11,3) cannot be an eigenvector of a nonidentity site permutation moving at most six qutrits. Consequently the same exclusion applies to any permutation with a nonidentity power moving at most six sites. The claim concerns literal permutations of tensor factors and their conjugates by local change of basis.

Let \(S\) be the moved set. If \(|S|\le 5\), the marginal on \(S\) is full rank. An eigenvector of a unitary supported on \(S\) has its marginal supported in the corresponding eigenspace, so the unitary would have to be scalar. A nonidentity factor permutation moves a computational basis vector and is therefore not scalar.

If \(|S|=6\), purity and maximal mixing of the five complementary sites give \(\rho_S=P/243\), where \(P\) is an orthogonal projector of rank 243. The cycle types on \(S\) are \(6\), \(4+2\), \(3+3\), and \(2+2+2\). A permutation of type \(4+2\) has a nonidentity square moving four sites, which was excluded above.

## A single six-cycle

The trace of the \(j\)-th power of a six-cycle acting on the six-qutrit space is \(3^{\gcd(6,j)}\), since each orbit of sites must have a constant symbol in a fixed computational basis word. By the cyclic character formula and the triangle inequality, every eigenspace has dimension at most
\[
(729+3+9+27+9+3)/6=130.
\]
This is below the required rank 243.

## Two three-cycles

Each three-cycle on three qutrits has eigenvalue multiplicities \(m(1)=11\), \(m(\omega)=m(\omega^2)=8\), where \(\omega=\exp(2\pi i/3)\). Indeed the traces of the two nontrivial powers are both 3, so Fourier inversion gives these multiplicities.

Suppose the product of the two cycles has eigenvalue \(\lambda\) on the state. With the first cycle in eigenvalue \(z\), the second must be in eigenvalue \(\lambda/z\). The joint sector therefore has dimension \(m(z)m(\lambda/z)\). The first triple is maximally mixed, so its \(z\)-sector has probability \(m(z)/27\), all of it in that joint sector. Since \(\rho_S\preceq I/243\), this requires
\[
m(z)/27\le m(z)m(\lambda/z)/243,
\qquad\text{hence}\qquad m(\lambda/z)\ge 9.
\]
All three values of \(z\) occur, and two choices have \(m(\lambda/z)=8\). This excludes every \(\lambda\).

## Three transpositions

Write the three disjoint swaps as \(F_1,F_2,F_3\). On two qutrits the normalized trace of a swap is \(3/9=1/3\). Maximal mixing on the two sites gives \(\langle F_3\rangle=1/3\), and maximal mixing on the four sites of the first two swaps gives \(\langle F_1F_2\rangle=1/9\). If the state were an eigenvector of their product with eigenvalue \(\lambda\in\{1,-1\}\), multiplying the eigenvalue equation by \(F_3\) would give \(1/9=\lambda/3\), a contradiction.

Local change of basis preserves the AME constraints, so conjugating the permutation by a tensor product of local unitaries gives the same exclusion. The argument leaves open permutations with no nonidentity power of support at most six, including an eleven-cycle.
