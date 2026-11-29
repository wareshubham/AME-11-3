# Five-site integrality gives a support gap from 729 to 761

Let p be any five-wise uniform probability distribution on eleven ternary
coordinates. The polynomial bound in product-overlap.md gives p(x) <= 1/729
for every string. The following dichotomy uses only the classical measurement
distribution: either it has exactly 729 positive entries, all equal, or it
has at least 761 positive entries. No assumption on rationality is needed.

Scale by 729 and form the array a(x) = 729 p(x) mod 1 with values in R/Z.
Its nonzero entries are precisely the strings of strictly intermediate mass
0 < p(x) < 1/729. All marginals on at most five sites vanish in R/Z,
because a specified j-site outcome has scaled mass 3^(6-j). If a itself
vanishes, normalization proves the first alternative.

Otherwise choose an inclusion-minimal site set S on which the marginal
of a is nonzero. It has at least six sites. Let H be the support of that
marginal. Deleting any one coordinate from S gives the zero marginal.
Consequently every coordinate line of H through one of its points contains
at least two points: a lone nonzero element of R/Z cannot sum to zero.

Select five sites of S in any order. Starting with the empty prefix, each
prefix in the projection of H extends in at least two ways to the next
coordinate. Indeed, take a point realizing that prefix and change only the
next coordinate along its line in H. Thus at least 32 five-site outcomes
occur in this projection. Each has some original string of strictly
intermediate mass: its extension in H has a nonzero sum modulo one, so at
least one summand was nonzero.

On these five sites every outcome has scaled mass three. Each needs at
least three strings because the scaled mass per string is at most one.
Each of the 32 outcomes just found needs at least four, since it contains
a positive summand smaller than one. Therefore the support size is at least

    3 * 243 + 32 = 761.

Combined with the arbitrary-phase exclusion of equality in
golay-continuous.md, this proves a lower bound of 761 in every product
basis of a hypothetical AME(11,3). The dichotomy alone does not exclude
the classical 729-string Golay distribution.

## What equality at 761 would entail

For any five sites in S, exactly 32 outcomes contain intermediate-mass
strings and each has exactly four positive strings. All other outcomes
have exactly three saturated strings. Each site in S takes exactly two
values among points of H: three values on a first site would yield at
least 3 * 2^4 outcomes by the same extension argument. On any selected
five sites the 32 projections of H are therefore the entire binary box;
the projections of all intermediate-mass strings must coincide with it.
For any one such five-site outcome, extending its prefix to all of S
gives at least 2^(|S|-5) points of H, each requiring a distinct original
string. Only four are available. Thus 6 <= |S| <= 7. This gives necessary
conditions for equality, without asserting that it is attainable.

Status: direct counting proof, pending independent review.
