# No one-site postselection can yield a stabilizer state

**Claim.** In a hypothetical AME(11,3), the three-dimensional Schmidt
space on the ten sites opposite any one site contains no stabilizer ray.
This also excludes local-unitary images of such rays. No restriction is
placed on the other conditional vectors.

The distinguished qutrit is maximally mixed. Every normalized vector in
its opposite Schmidt space can therefore be obtained by choosing a suitable
measurement basis and outcome on that qutrit. Suppose the first normalized
conditional vector is a stabilizer state G, and call the other two U,V.
Write the global vector as (|0>G + |1>U + |2>V)/sqrt(3).
The five-site identities including the flag imply, for every physical
Pauli E of weight at most four on the ten sites, that off-diagonal
matrix elements between distinct conditional vectors vanish. In particular
U is orthogonal to every E G of weight at most four. They also imply
that G is four-uniform.

## Extract one stabilizer syndrome from U

Let L be the ten-dimensional stabilizer label space of G. Use a common
stabilizer basis indexed by F3^10 (characters of L), with G at label
zero. Each physical Pauli shifts all labels by a fixed syndrome s(E),
possibly with label-dependent phases. Choose any label b occurring in U.
Since E G occupies just the basis label s(E), no weight-at-most-four
Pauli has syndrome b. Taking inverses rules out -b as well. Identity
has syndrome zero, so b is nonzero.

For every nonidentity Pauli P in L of weight at most five, choose its
phase so P fixes G. The reduced state on the ten sites is the equal
mixture of G,U,V. Its expectation on the projector onto P's eigenvalue
one is 1/3, by maximal mixing on the support of P. G already contributes
the whole 1/3. Positivity forces U and V to have zero component in that
eigenspace. In particular b(P) is nonzero when expressed as an exponent
modulo three. The same b works for *all* such P.

## Build the forbidden eleven-site state

Choose a Pauli T of syndrome b, with T^3=I, and form

    Phi = sum over j in F3 of |j> T^j G / sqrt(3).

This is a stabilizer state. Prepare |+>G and apply controlled T^j from
the flag. Controlled qutrit Paulis are Clifford gates: a target Pauli
acquires a flag Z power under conjugation, and the flag X acquires T.
Equivalently one can choose a product of controlled shifts and controlled
phases; any quadratic control phase introduced is itself Clifford.

For five sites including the flag, all three diagonal blocks on the other
four sites are maximally mixed, since G is four-uniform and T is a product
Pauli. All off-diagonal blocks vanish because no Pauli on the four sites
has syndrome b or -b, the differences between the three labels.
For five sites excluding the flag, test any nonidentity Pauli P supported
there. If its label is outside L its diagonal expectation vanishes in
each basis vector. If it belongs to L, its three eigenvalues on G,TG,T^2G
sum to zero since b(P) is nonzero. These checks prove that Phi is AME.

This contradicts the nonexistence of a length-eleven trace-Hermitian
self-dual additive GF(9) code of minimum distance six (the Singleton bound
also excludes larger distance). Thus no such G can be a conditional vector.
Local changes of basis on the ten sites preserve all AME identities, giving
the local-unitary extension. [Danielsen, section VI](https://www.codetables.de/larsed/gf9selfdual.pdf)

**Covering-radius consequence.** For every five-uniform ten-qutrit
stabilizer state G, Paulis of weight at most four applied to G span the
full ten-qutrit Hilbert space. Otherwise a missing syndrome b would give
the same forbidden construction: the constraint involving weight-five
members of L is vacuous for five-uniform G. This establishes covering
radius at most four without a generator-specific enumeration. For a
four-uniform G the proof only excludes missing syndromes simultaneously
nonzero on every low-weight stabilizer label. Independent review pending.
