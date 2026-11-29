# Cubic phases cannot realize the 729-term equality case on affine support

Assume a candidate has affine ternary support of size 729 in some product
basis. A local translation makes the support a linear code C of dimension
six. All amplitudes have equal modulus by the product-overlap bound, C has
minimum distance at least five, and its projection onto every five sites is
surjective. Write its unit phases as u(x), x in C, and omega=exp(2 pi i/3).

**Claim.** No candidate can satisfy, up to a constant phase factor,

    u(x) = omega^Q(x) h(x),     h(-x) = conjugate(h(x)),

where Q is a homogeneous ternary quadratic form on C and h has arbitrary
unit-modulus values subject to the displayed condition. In particular this
excludes every ternary phase polynomial of total degree at most three in
affine support coordinates: after translation its constant is global, its
degree-two part is Q, and its linear and cubic terms are odd.

Fix a five-site row set S and write E for the words supported in its
complement. Surjectivity onto S gives dim E=1; let e generate E. Every
row of the flattening has three entries. Rows either have disjoint column
sets or identical column sets (cosets of E on the complementary sites).
Rows with identical column sets differ by a word supported on S. The
subspace of such words has dimension at most one: evaluation at any fixed
site in S is injective since a nonzero word must use all five sites.
If its dimension is zero, row orthogonality holds regardless of phase.

Otherwise let d generate this subspace. On the block through zero the
rows indexed by d and -d share the columns indexed by 0,e,-e. Orthogonality
requires their three phase ratios to sum to zero. Three unit complex
numbers summing to zero form an equilateral triangle; the ratios at e
and -e must differ. Their quotient is

    u(d+e) u(-d-e) / (u(d-e) u(-d+e)).

The h factors cancel exactly. Writing B(d,e)=Q(d+e)-Q(d)-Q(e),
the quotient is omega raised to 4 B(d,e). Thus B(d,e) is nonzero in F3.

Now discard h. For the quadratic phase alone, every block for this cut
has entries omega raised to Q(x+a d+b e), with a,b in F3 and fixed x.
Removing unit row and column factors leaves omega raised to ab B(d,e).
Since B(d,e) is nonzero, the three Fourier rows are orthogonal.
Together with the disjoint-column case this works for every cut. The
row norm squared is 3/729=1/243. Hence the quadratic state alone would
be AME(11,3).

Such a state is a stabilizer state: translations along a basis of C
compensated by the linear phase B(d,x), extended linearly to the ambient
space, give six independent Pauli symmetries up to phase. Five further
independent Z operators come from the annihilator of C. The length-eleven
classification excludes this stabilizer state, proving the claim.
[Danielsen, section VI](https://www.codetables.de/larsed/gf9selfdual.pdf)

**Remaining question.** For entirely unrestricted phases every translated
three-by-three block must still have orthogonal rows. Along three columns
the ratio of any two rows is a constant times a ternary character of
nonzero slope (every permutation of three symbols is affine). Therefore
its multiplicative second difference in the column direction is one.
The transposed statement also holds, since a scaled square matrix with
orthogonal equal-norm rows has orthogonal columns. These are necessary
equations on all 729 phases. Whether they force the antipodal products
u(x)u(-x) to have quadratic form is unresolved here.
Independent review pending.
