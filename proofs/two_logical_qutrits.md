# A Weyl support obstruction for two-logical-qutrit Clifford encodings

Consider states of the form \(C(|\psi\rangle\otimes |0\rangle^{\otimes 9})\), where \(C\) is an eleven-qutrit Clifford and \(\psi\) is a normalized pure two-qutrit state. The results also apply after arbitrary physical local unitaries. This note uses the [stabilizer distance consequence of Danielsen's classification](stabilizer.md).

## Reduction to two-qutrit Weyl support

Use the Weyl convention \(W_{x,z}|y\rangle=\omega^{z\cdot y}|y+x\rangle\), with \(x,z,y\in\mathbb F_3^2\) and \(\omega=e^{2\pi i/3}\). Write \(a_v=\langle\psi|W_v|\psi\rangle\). Negating a label gives the adjoint up to phase, so \(|a_v|^2\) depends only on the projective ray \([v]\). Two Weyls commute exactly when their labels have symplectic pairing zero.

Suppose an isotropic two-dimensional logical subspace \(L\) has \(a_v\ne0\) at all four of its nonzero projective directions. Before encoding, take \(L\) together with the nine ancilla \(Z\) directions. This gives an eleven-dimensional isotropic space. Every Weyl in it has squared expectation \(|a_v|^2\), where \(v\) is its logical part and \(a_0=1\). Clifford conjugation preserves the isotropic dimension and these squared expectations. The resulting eleven-dimensional physical label space contains a nonzero label of weight at most five by Danielsen's classification. Its Weyl has nonzero expectation, contradicting maximal mixing of any five-site marginal containing its support.

Let \(\eta=\min_{[v]\in\mathbb P(L)}|a_v|^2\). A five-site cut containing the low-weight label also contains its distinct negative. Orthogonality of the \(3^{10}\) Weyls on the cut gives
\[
\operatorname{Tr}(\rho_A^2) = \frac{1}{243}
\sum_{\operatorname{supp}(u)\subseteq A}
\left|\langle W_u\rangle\right|^2
\quad\Longrightarrow\quad
\max_{|A|=5}\operatorname{Tr}(\rho_A^2) \ge \frac{1+2\eta}{243}.
\]
Physical local unitaries preserve the eigenvalues and purity of every marginal.

## Inputs covered by the reduction

- **At most ten zero Weyl directions.** Each of the 40 projective directions lies on four of the 40 isotropic planes. A hitting set for the planes therefore needs at least ten points. The [Lean proof](../formalization/Ame11_3/TwoQutritWeyl.lean) excludes a hitting set of size ten as well. An AME output in this Clifford family therefore requires at least eleven exact projective Weyl zeros. Lean also verifies an eleven-point set meeting every plane, so the threshold is sharp for arbitrary sets of rays. The exclusion covers almost every logical input, since vanishing on any of the four rays of a fixed plane imposes a proper real polynomial equation on the normalized state.
- **Product inputs.** For each one-qutrit factor, Parseval and purity give a total squared expectation of two on the eight nonidentity Weyls. Choose a ray on each site with squared expectation at least \(1/4\). The four projective directions in their joint plane have squared expectations at least \(1/16\), giving worst five-site purity at least \(1/216\).
- **At most three nonzero computational amplitudes, with arbitrary magnitudes and phases.** If their support lies on an affine line, an affine computational basis permutation puts that line on one coordinate axis. Such permutations are Clifford, so this reduces to the product case. Otherwise the support is a noncollinear triple \(a,b,c\). Take \(x=b-a\) and choose nonzero \(z\) with \(z\cdot x=0\). The phase direction \((0,z)\) has nonzero expectation, since the total probability lies on two eigenvalues and a sum of two cube roots with positive coefficients cannot vanish. For each of the three directions \((x,jz)\), the expectation has exactly one nonzero term, from the ordered pair \(a,b\). These four directions form a commuting plane.
- **Equal-magnitude inputs with sixth-root relative phases.** The [exact C++ search](../experiments/two_qutrit_weyl_support.cpp) checked all 6,725,601 nonzero vectors modulo global phase with entries in \(\{0,1,\zeta,\ldots,\zeta^5\}\), where \(\zeta=1+\omega\). Every vector had a complete commuting plane. The search takes the first nonzero entry to be one and traverses all seven choices at each later entry. It generates the 40 canonical projective directions, enumerates their distinct isotropic spans, and evaluates unnormalized expectations in the integer basis \(1,\omega\) of \(\mathbb Z[\omega]\). A nonzero unnormalized expectation \(a+b\omega\) has squared modulus equal to the positive integer \(a^2-ab+b^2\). A vector with \(s\) nonzero entries therefore has \(\eta\ge 1/s^2\ge 1/81\), giving worst five-site purity at least \(83/(81\cdot243)\). The C++ enumeration and the Clifford encoding argument are outside Lean.

## Additional constraints on an encoder

Let \(S\) be the nine-dimensional physical isotropic subspace of ancilla stabilizer labels. If the output is AME, \(S\) has minimum nonzero weight at least six. Identify \(S^\perp/S\) with the logical symplectic space. For a set of sites \(J\), let \(V_J\) be the physical labels supported on \(J\), \(s_J=\dim(S\cap V_J)\), and \(D_J\subseteq S^\perp/S\) the image of \(S^\perp\cap V_J\). Set \(t_{[u]}=|a_u|^2\). Weyls outside \(S^\perp\) have zero expectation. For each \(u\in D_J\), its \(3^{s_J}\) preimages in \(V_J\) all have squared expectation \(t_{[u]}\) (or 1 at the logical identity), since the stabilizers act by scalar phases. Thus
\[
3^{|J|}\operatorname{Tr}(\rho_J^2)
=3^{s_J}\left(1+2\sum_{[u]\in\mathbb P(D_J)}t_{[u]}\right).
\]
On a five-site cut \(A\), all nonzero directions of \(D_A\) must be zero. For its six-site complement \(B\), purity equality for a pure global state gives \(3^{s_B}(1+2\sum_{[u]\in\mathbb P(D_B)}t_{[u]})=3\). In particular \(s_B\le1\), and \(s_B=1\) forces all nonidentity logical directions in \(D_B\) to vanish as well.

The logical rank-one condition also implies a linear test for zero sets. Weyl orthogonality gives \(\sum_r t_r=4\), with the sum over all 40 rays. Purity gives
\[
9t_v=9\operatorname{Tr}(\rho W_v\rho W_v^\dagger)
=\sum_w |a_w|^2\omega^{\langle v,w\rangle}.
\]
The first equality uses \(\rho=|\psi\rangle\langle\psi|\), and the second follows by expanding both density operators in the Weyl basis. Grouping \(w\) and \(-w\) gives a contribution of \(2t_{[w]}\) if \(w\) commutes with \(v\), and \(-t_{[w]}\) otherwise. With the identity contribution this yields \(\sum_{r\perp v}t_r-3t_v=1\). These are necessary equations for a candidate zero set that meets every plane. The [LeftToSolve brief](https://lefttosolve.com/p/OpenQuantumProblem35.ame_11_3_open/agent.txt) uses the same equations to screen selected graph syndrome spaces.

The [zero-pattern follow-up](weyl_zero_patterns.md) gives an exact witness for the linear relaxation and a stronger necessary probability bound for pure states. Arbitrary two-qutrit inputs whose zeros meet every commuting plane remain open, as does unrestricted AME(11,3).
