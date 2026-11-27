# Necessary conditions for AME(11,3)

Assume a normalized pure state of eleven qutrits with every five-site reduced density matrix equal to I/243. Smaller marginals are maximally mixed by partial trace. The general existence question remains open in the [problem listing](https://qiqc-op.com/problem/op_439ae5e7e9b3b043/).

## Stabilizer exclusion

For a pure qutrit stabilizer state the Pauli labels form a maximal isotropic subspace of dimension eleven over GF(3). Pairing the two labels on each site identifies it with a trace-Hermitian self-dual additive code over GF(9), preserving support. Every nonidentity stabilizer has expectation of modulus one. A maximally mixed marginal has zero expectation for every nonidentity Pauli supported on it. The code would therefore have minimum weight at least six. Danielsen explicitly rules out distance six in section VI, and the Singleton bound gives distance at most six. This excludes stabilizer states and their local-unitary images. [Danielsen, sections I and VI](https://www.codetables.de/larsed/gf9selfdual.pdf)

## Two-copy swap probabilities

For a labeled set A of antisymmetric outcomes, expansion of the local projectors (I ± swap)/2 gives the probability

    2^(-11) sum over S of (-1)^|A intersect S| Tr(rho_S^2).

The subset swap expectation equals the reduced purity by contracting the two copies. Schmidt spectra across complementary cuts give purity 3^(-min(|S|,11-|S|)). Grouping by intersection sizes or applying all eleven local sum/difference operations directly gives the same result. For |A| = 0,2,4,6,8,10 the respective numerators over 62208 are 1389,363,89,23,5,3. All odd outcomes vanish by global swap symmetry. Each entry is per labeled pattern. All probabilities pass positivity. See the two-copy manifest and append-only experiment log.

## Three overlapping diagonal projectors are impossible

Fix five sites B. For each other site j the six-site marginal on Bj is P_j/243, where P_j is a rank-243 orthogonal projector by Schmidt decomposition. Tr_j P_j = I on B. Suppose three distinct extensions j have diagonal P_j in compatible single-site bases (the basis on each shared site is fixed).

Idempotence makes each diagonal entry zero or one. For each outcome b on B the partial trace identity forces exactly one allowed outcome on j. In the joint measurement of the eight sites, all three added outcomes are therefore deterministic functions of b. The 243 values of b are equiprobable, giving 243 equiprobable eight-site strings. Every five coordinates of those strings are uniform by the AME hypothesis.

Condition on any three of the original five outcomes. Nine equiprobable strings remain, and each pair of the five unfixed coordinates is uniform. Write omega for a primitive cube root of unity. The constant and the ten functions omega^x and omega^(2x), two per unfixed coordinate, are orthonormal on those nine strings. Their mutual inner products vanish by one- and two-coordinate uniformity. This would require eleven orthonormal functions in a space of dimension nine. Contradiction.

Thus in any fixed product basis and for any fixed five sites, at most two of their six extensions have diagonal reduced projectors. This uses the shared measurement distribution and allows arbitrary complex amplitudes. A single projector can satisfy all its local identities: the diagonal projector onto six ternary coordinates summing to zero modulo three has rank 243 and tracing out any coordinate gives I. The unresolved case involves coherent, overlapping projectors arising from one common pure state.

Review status: the probability table has two exact computational checks (grouped and labeled) in one implementation. The projector argument is a direct dimension count. Independent human review is pending.
