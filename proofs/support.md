# Product-basis support of a putative AME(11,3) state

**Theorem.** In every local orthonormal product basis, each squared amplitude is at most \(1/729\). Each of the 243 outcomes on any five sites has at least three nonzero completions. The support size is 729 or at least 735. At size 729 every nonzero coefficient has magnitude \(1/27\), and the support is equivalent to the ternary Golay code. At that size the phase equations below are necessary and sufficient. Support size 729 is impossible with real coefficients up to overall phase. Nonnegative coefficients are impossible at any support size.

## Squared-amplitude bound

Fix a product basis, write the normalized state as \(\sum_x c_x |x\rangle\), and sample \(X\) with law \(p(x)=|c_x|^2\). The diagonal entries of the marginals say that every five coordinates of \(X\) are jointly uniform. Fix a word \(x\) and condition on \(X_1=x_1\), an event of probability \(1/3\). The ten remaining coordinates are four-wise uniform. Let \(D\) count their mismatches with \(x\). For \(0\le k\le 4\), its falling factorial moments are \(\mathbb E[(D)_k]=(10)_k(2/3)^k\), by expanding over ordered tuples of distinct mismatch indicators.

Take \(F(t)=(t-5)(t-6)(t-8)(t-9)\). On integer distances it is nonnegative, and \(F(0)=2160\). The identity

\[
F(t)=(t)_4-22(t)_3+212(t)_2-1040(t)_1+2160
\]

gives \(\mathbb E[F(D)]=80/9\). Thus

\[
\Pr(D=0\mid X_1=x_1) \le \frac{80/9}{2160}=\frac1{243},
\qquad p(x)\le\frac1{729}.
\]

The same argument holds conditioning on any one site. The [exact polynomial search](../experiments/support_atom_bound.py) found this certificate. The falling factorial calculation verifies it directly.

Every five-site outcome has probability \(1/243\), so at least three words of positive probability complete it. This gives at least 729 support words. To see the gap above 729, let the support size be \(729+r\) and give each support word deficit \(1-729p(x)\) in \([0,1)\). The total deficit is \(r\), and the deficit over the completions of any fixed five-site outcome is the number of its completions minus 3, an integer. If \(1\le r\le5\), there are at least \(r+1\) words with positive deficit. Select \(r+1\) of them and distinguish them using at most \(r\) coordinates. Start with no coordinates and add a coordinate that splits a class of words with identical projections until every class is a singleton. Extend this set of coordinates to five sites. These sites have at least \(r+1\) distinct outcomes with positive integer deficit, which contradicts the total deficit \(r\).

## The case of 729 coefficients

At 729 words every positive probability attains the bound. For any two distinct support words sharing a site, apply equality in the polynomial argument at that site to one of the words. The other has positive conditional probability, so its distance from the first must be a root of \(F\), namely 5, 6, 8 or 9. Words sharing no sites have distance 11. Thus the support has minimum distance at least 5. Its radius-two Hamming balls are disjoint and each has size \(1+11\cdot2+\binom{11}{2}2^2=243\). The balls cover all \(3^{11}\) words. The uniqueness theorem for unrestricted codes with the Golay parameters makes the support equivalent, by coordinate and symbol permutations, to the linear ternary Golay code \(G\) with parameters \([11,6,5]_3\). [Delsarte and Goethals, 1975](https://doi.org/10.1016/0012-365X(75)90047-3)

Write the coefficient on \(x\in G\) as \(z(x)/27\), where \(|z(x)|=1\). For a cut \(S\mid T\) with \(|S|=5\), write \(U=G\cap\mathbb F_3^S\) and \(V=G\cap\mathbb F_3^T\), where vectors in either coordinate subspace are zero off that set. Since the dual Golay code has minimum distance 6, the projection of \(G\) to \(S\) is onto. Indeed, any nontrivial linear functional on \(\mathbb F_3^S\) annihilating the image would give a nonzero dual word of weight at most 5. Hence \(\dim V=1\), and the diagonal marginal equations hold for all choices of phases. [Golay and dual Golay parameters](https://pure.tue.nl/ws/files/1447906/462074.pdf)

Two distinct rows of the coefficient matrix across the cut share a column exactly when their row labels differ by the projection of some nonzero \(u\in U\). If they share a column, choose a codeword \(x\) in the first row at that column. The common columns are parameterized by \(x+kv\) in the first row and by \(x+u+kv\) in the second, where \(v\) is any nonzero element of \(V\) and \(k\in\mathbb F_3\). Thus row orthogonality is exactly the condition that

\[
\sum_{k\in\mathbb F_3} z(x+u+kv)\overline{z(x+kv)}=0
\]

for every such cut, \(x\), and \(u\). The row sum consists of three numbers of unit modulus. Three such numbers sum to zero exactly when they are a common unit scalar times the three cube roots of unity. Equivalently, with \(\omega=e^{2\pi i/3}\), the phase constraints are

\[
\frac{z(x+u+v)z(x)}{z(x+u)z(x+v)}
\in\{\omega,\omega^2\}
\qquad
(x\in G,\ u\in U\setminus\{0\},\ v\in V\setminus\{0\}).
\]

For sufficiency apply this condition to each pair of distinct columns in a shared row pair. The three summands then have distinct ratios in the cube-root group, so they sum to zero. A weight-five word of \(G\) supplies a cut with nonzero \(U\). The three unit summands on that cut cannot cancel when the coefficients are real up to a common phase, since they are then each \(1\) or \(-1\).

## Nonnegative coefficients at any support size

If all coefficients in some product basis are nonnegative up to overall phase, two support words cannot agree on six sites. Such words would contribute a positive term to an off-diagonal entry of the marginal on the other five sites, and every summand would be nonnegative. The support would have minimum distance at least 6. Deleting one coordinate would preserve its size and give a ternary code of length ten and minimum distance at least 5. Its disjoint radius-two balls would occupy at least \(729(1+10\cdot2+\binom{10}{2}2^2)=729\cdot201>3^{10}\) words, which is impossible. This also excludes states that can be made nonnegative by local unitaries.

[The Lean project](../formalization/README.md) formalizes the support bound, the support gap, the code parameters at equality, and the nonnegative-amplitude exclusion. It proves the phase criterion for affine-closed supports and takes Golay uniqueness as an explicit hypothesis for identifying the support and excluding real amplitudes at equality. The [Golay phase exclusion](golay_phases.md) also handles arbitrary complex phases with an exact certificate. The case of support at least 735 remains open.
