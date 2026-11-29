# Eleven rank-eight subcodes excluded by logical dephasing

Append the coordinate check x_i=0 to the two parity checks of the previously
recorded rank-nine graph subcode, separately for each of the eleven sites.
Each kernel has dimension eight and encodes three logical qutrits. As in
the rank-nine derivation, logical cosets are indexed by (t,s) with physical
words (x,Gx+H^T t) and s=Hx. Their symplectic product, up to an overall sign,
is t.s' - s.t'. Enumerate all words and retain projective directions with
minimum representative weight at least six. These are the only directions
allowed nonzero expectation.

For any pure three-qutrit logical state let p_v be squared Pauli expectation
modulus per inverse pair. Pauli Parseval gives total weight 13. Dephasing by
powers of v has purity (1+2p_v)/3 and retains only commuting Pauli terms.
Its purity in that basis is (1+2 sum_{u commuting with v} p_u)/27.
Hence for every one of 364 directions v the commuting sum minus 9p_v
equals 4. Variables outside the retained set have value zero.

For each coordinate subcode the augmented system has full column rank
modulo 101. Thus an integer maximal minor is nonzero modulo 101 and also
over the reals, so the constant column is outside the span of the variable
columns. Even unrestricted real unknowns cannot solve these equations.
In coordinate order 0 through 10 the augmented ranks are
46,43,43,43,46,40,37,35,25,46,55. The enumerator and modular pivot checker
are rank_eight.py and check_rank_eight.py under research. This excludes
all syndrome sectors of these particular label spaces and their local
unitary images. Independent review pending; general rank eight remains open.
