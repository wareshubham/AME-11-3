# At least six terms in every common stabilizer basis

A common stabilizer basis means a joint eigenbasis for a single maximal
commuting eleven-qutrit Pauli label space. Its vectors may be entangled.
For an AME(11,3) state, at least six coefficients in any such basis must
be nonzero. This allows arbitrary complex coefficients.

Label the eigenvectors by x in F3^11. By choosing a complementary
Lagrangian and phase conventions, diagonal Paulis act as characters
Z_b and translation Paulis X_d shift the labels by d. Equivalently
these coordinates can be obtained by conjugating the standard Pauli
operators by a Clifford. We always apply the physical weight
classification in the original eleven-site frame.

Write A for the support labels and w_x for their probabilities. Every
maximal commuting physical Pauli space contains a nonidentity label of
weight at most five by Danielsen's classification. If the state is AME,
the expectation of such a Pauli vanishes. Applied to the basis-defining
space, this says that a nontrivial character has each of its three
outcomes with probability 1/3. For |A| at most five, some outcome contains
only one support label, say h. Hence w_h=1/3. Supports of fewer than three
labels are already incompatible with this uniformity.

**Unique-difference criterion.** Suppose two different support labels x,y
have w_x+w_y>1/3, and d=y-x has just one ordered representation as a
difference of support labels. Take the ten-dimensional space of diagonal
Paulis Z_b with b.d=0, and adjoin X_d. This is a maximal commuting
Pauli space. Each diagonal member has nonzero expectation, since x and y
are in the same outcome, whose mass exceeds 1/3. Each member translating
by d has a single nonzero summand in its expectation, connecting x and y.
Negation gives the same conclusion for translations by -d. Thus all
members have nonzero expectation, contradicting the low-weight member
guaranteed by the classification.

Let r be the affine dimension of A. If r<=2, all support labels agree
on at least nine independent diagonal character eigenvalues. The rank-nine
exclusion applies. Otherwise r>=3. The affine relations between m=|A|
labels form a vector space of dimension m-r-1<=1. A repeated nonzero
ordered difference gives a nonzero affine relation over F3 on at most four
labels. Its coefficient at each endpoint of either pair is nonzero:
different pairs with the same directed displacement either have four
distinct endpoints or overlap to form a ternary three-point line.

If no nonzero difference repeats, choose h and any other point. Otherwise
the nonzero relation is unique up to scalar; r>=3 forces m=5 in this case.
At least one of the five labels is outside the support of that relation.
Every difference incident to this outside label is unique, since any
repetition would give a relation with a nonzero coefficient there. Pair it
with h, or, if it equals h, pair h with any other point. The pair has total
mass strictly greater than 1/3 and satisfies the criterion. This finishes
the exclusion.

The bound concerns terms from a common eigenbasis. It does not establish
a lower bound of six for decompositions using stabilizer states taken from
different bases. Independent review pending.
[Rank-nine exclusion](rank-nine-cosets.md) ·
[Danielsen, section VI](https://www.codetables.de/larsed/gf9selfdual.pdf)
