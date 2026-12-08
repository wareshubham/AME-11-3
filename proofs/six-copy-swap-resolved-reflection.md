# Swap-resolved reflection Gram constraints

The [split-cone assignment](../experiments/six-copy-split-cones/result.json) satisfies the sampled two-array reflection tests. The same arrays can be tested separately in symmetric and antisymmetric sectors of an open-wire swap. This adds constraints between four, five and six-copy diagram coordinates without changing the state ansatz.

Take a \(k\)-copy contraction with \(k=3\) or \(4\), and split off two ket vertices as the first group. Its uncontracted array is \(A=\psi\otimes\psi\). Let \(B\) be the conjugate, partially contracted array of the remaining \(2k-2\) vertices, with its open ports aligned so that \(\langle B,A\rangle=f(G)\). Let \(T\) swap the two open ports at one site. It is a self-adjoint unitary. Write \(D\) for the doubled norm diagram of the second group and \(D'\) for the same doubling with those two boundary wires exchanged. Write \(G'\) for the original diagram with the two selected ket images exchanged at that site. Then \(\langle B,TB\rangle=f(D')\) and \(\langle B,TA\rangle=f(G')\). Also \(\langle A,TA\rangle=\operatorname{Tr}\rho_i^2=1/3\). The two Gram matrices obtained by applying \(I+T\) and \(I-T\) are therefore
\[
 \begin{pmatrix}
 1\pm1/3 & f(G)\pm f(G')\\
 \overline{f(G)\pm f(G')} & f(D)\pm f(D')
 \end{pmatrix}\succeq0 .
 \tag{1}
\]
One may use the projector \((I\pm T)/2\) and multiply its Gram by two. Real part and site averaging preserve the resulting inequalities. The same Schmidt reductions used by the existing model apply to all diagrams. A cut only needs the indicated coordinates, and the two sectors use the same \(D,D'\). Summing the two matrices recovers the ordinary unprojected condition, up to its common factor of two.

## Registered audit

Audit the exact assignment in experiments/six-copy-split-cones at the snapshot containing this registration. Regenerate the original terminal ordering and append its 275 additional doubled coordinates using the existing split convention. For each of the first 20 sorted nonzero \(k=3,4\) coordinates of the original magnitude-bounded assignment, use every pair of ket vertices and every site for the swap. Apply (1) when the four reduced diagrams are determined by the archived assignment. Do not assume a value for a diagram absent from its terminal order. Zero is available only for listed terminal coordinates omitted by the sparse assignment. Use one process, one numerical-library thread, exact rational checks, no new seed, a 240-second wall bound and a 1 GiB address-space cap. Confirm the projection normalizations on small diagram controls. Retain all failure counts and the first exact diagnostic. This is a fixed-witness test, not a free-law solve.

## Exact result

The archived split-cone witness violates the swap-resolved condition. Of 1,980 candidate cuts and site choices, 1,597 determined all four entries from that assignment. All 648 complete three-copy cases passed. Among the 949 complete four-copy cases, 58 symmetric and 103 antisymmetric determinants were strictly negative. The respective negative diagonal counts were 28 and 85. Counts are over the sampled cut and site choices, so repeated diagrams can contribute multiple times. The two first failures were also reconstructed using separate graph wiring, reverse-order Schmidt elimination, and exact Schur complements. [Audit and replay instructions](../experiments/six-copy-swap-resolved/README.md) · [Exact result](../experiments/six-copy-swap-resolved/result.json)

For example, at the first antisymmetric failure the lower diagonal is
`4374572889336799/103860626432694884438952600 - 1/10460353203`,
which is strictly negative. This excludes the archived assignment as an AME moment vector despite its success on the earlier split constraints. Feasibility of the strengthened constraints with free coordinates and the existence of unrestricted AME(11,3) remain open.
