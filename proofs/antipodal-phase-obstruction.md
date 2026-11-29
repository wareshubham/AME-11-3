# An odd-order support obstruction for antipodal root-of-unity phases

**Scope.** Choose any affine ternary subspace of eleven sites, of any
dimension k, including full support. Use equal amplitude magnitudes and
translate the origin onto the support by local symbol shifts. In the
resulting linear space C let the unit phase at x, up to a global scalar,
be omega^Q(x) h(x), where omega is a primitive cube root, Q is a ternary
quadratic form, h takes root-of-unity values, and h(-x)=conjugate(h(x)).
There is no degree restriction on h or common order restriction beyond
being roots of unity on a finite set. No such state is AME(11,3).

**Proof.** Drop h to obtain a reference state phi. It is a pure stabilizer
state: k translations along a basis of C, compensated by linear Pauli
characters from polarizing Q, stabilize phi up to phase. The 11-k independent
Z characters annihilating C complete its stabilizer. Fix any Pauli P in
this stabilizer and write a in C for its translation part. Since P acts
on phi by a scalar, each summand in the expectation on the modified state,
up to that same scalar and normalization, is h(x) conjugate(h(x+a)).
The involution x -> -x-a preserves this value. It has exactly one fixed
point on C since 2 is invertible over F3. Thus the sum consists of one
root of unity and twice a sum of roots of unity.

Such a sum cannot vanish. Choose a common primitive Nth root for all the
summands. Encode their multiplicities by an integer polynomial F with
exponents in [0,N-1]. Every coefficient is even except the one containing
the fixed point. Hence F modulo 2 is a monomial. Vanishing would imply
that the monic cyclotomic polynomial Phi_N divides F over the integers.
Modulo 2, Phi_N is still monic of positive degree with constant term one
(including N=1), so cannot divide a monomial. This contradiction proves
that every reference stabilizer label retains a nonzero expectation.

By Danielsen's length-eleven classification every maximal isotropic ternary
Pauli label space has a nonidentity element of weight at most five. Such a
Pauli must have zero expectation in an AME state. The argument also applies
after any eleven-qutrit Clifford: the entire nonvanishing label space is
mapped to another maximal isotropic label space, to which the same
classification applies. Local changes of product basis preserve AME as well.
[Danielsen, section VI](https://www.codetables.de/larsed/gf9selfdual.pdf)

**Construction consequence.** Every ternary exponent polynomial of total
degree at most three in affine coordinates decomposes into a global
constant, a quadratic form, and an odd function. This eliminates the
whole equal-magnitude cubic family at once. More generally a ternary
candidate on such support needs a nonquadratic even part at every
choice of origin. The finite-order assumption on h is used in the
cyclotomic divisibility step. General continuous phases, unequal
magnitudes, and unrestricted eleven-qutrit states remain open.
Independent proof review pending.
