# Scoped exclusions for AME(11,3)

Independent review status is pending.

## Qutrit stabilizer states

**Claim.** No pure eleven-qutrit Pauli stabilizer state is AME.

Modulo phases, the stabilizer of a pure qutrit stabilizer state is an
11-dimensional maximal isotropic subspace of the Pauli labels over GF(3).
Identifying each site's pair of labels with an element of GF(9) gives a
Hermitian trace-self-dual additive code. Hamming weight is the number of
sites where the Pauli acts nontrivially. Danielsen's classification gives
maximum minimum distance 5 at length 11.

A nonidentity stabilizer element has expectation of modulus one after
removing its phase. If it has weight at most five, enlarge its support
to a five-site subset. Its restriction is traceless and thus has zero
expectation in the maximally mixed marginal on that subset. The AME
condition therefore requires minimum distance at least 6, contradicting
the classification.

[Danielsen, Section II and Section VI, Tables II–III](https://arxiv.org/abs/1106.2428)

## States with 243 computational-basis terms

**Claim.** No eleven-qutrit pure state with exactly 243 nonzero coefficients
in a product basis is AME.

The diagonal of each five-site marginal is the probability distribution
of the corresponding projection of the support. All 243 projected strings
must occur with probability 1/243. With 243 terms, each occurs exactly once.
Thus the support is an index-one orthogonal array of strength five.

Fix any three columns to any prescribed triple. Nine rows remain because
every assignment to two more columns occurs exactly once with that triple.
The remaining eight columns have every ordered symbol pair exactly once
in each pair of columns. On the nine rows each column's centered
symbol-indicator functions span a two-dimensional real subspace of the
eight-dimensional space perpendicular to the constant function. Distinct
columns yield orthogonal subspaces because their symbol pairs are uniform.
Eight such subspaces would require 16 dimensions. This contradiction also
applies in any local product basis, since the AME marginal condition is
invariant under local basis changes.

[AME states and classical MDS codes](https://arxiv.org/abs/1608.06957)
