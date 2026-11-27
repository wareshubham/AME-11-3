# Support, amplitudes and Pauli symmetries

Assume a pure AME(11,3). In any product basis, measuring all sites gives a
five-wise uniform distribution. Conditioning on one coordinate leaves ten
four-wise uniform coordinates. The ternary characters supported on at most
two of them are orthonormal: the ratio of distinct characters is nonconstant
on at most four coordinates. Their number is 1 + 20 + 4 binom(10,2) = 201.
Each of the three conditioning outcomes therefore needs at least 201 strings,
giving a support lower bound of 603.

For a five-site flattening M, the rows have squared norm 1/243 and are
orthogonal. Thus M* M is a projector divided by 243 (star denotes adjoint).
Each column has squared norm at most 1/243. In particular two distinct strings
differing on at most five sites have total probability at most 1/243: take the
five row sites to include their differences.

## Exclusion of ten independent Pauli symmetries

Suppose the state lies in a joint eigenspace of ten independent commuting
ternary Pauli generators. The eigenspace encodes one qutrit. Extend the
generators by any logical Pauli direction to a maximal commuting group.
By Danielsen's length-eleven classification, its additive label code contains
a nonzero word of weight at most five. Its Pauli expectation must vanish
by the marginal condition. It cannot belong to the original subgroup,
whose elements act as scalars. On the logical space it therefore acts as a
nontrivial power of the chosen Pauli up to phase. Both nontrivial powers
have zero expectation by conjugation. Repeating for all four directions
annuls every traceless logical Pauli expectation. The logical density
matrix would be I/3, contradicting purity.

This also excludes superpositions of two vectors from a common stabilizer
basis: their eigenvalue characters agree on a subgroup of rank ten.
The rank-nine case remains open here. Independent review pending.
[Danielsen, section VI](https://www.codetables.de/larsed/gf9selfdual.pdf)
