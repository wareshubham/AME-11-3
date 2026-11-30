# Feasible tracial moments for overlapping marginal projectors

Fix seven sites of a hypothetical pure AME(11,3) state. Let `P` be
the rank-81 marginal projector on these sites, and `Q_i` the
rank-729 lift of the six-site projector obtained by omitting site `i`.
The marginal identities imply `P ≤ Q_i`. For distinct `i,j`,
tracing the two identity factors out of the overlap leaves the
purity of the common five-site marginal, so
`Tr(Q_i Q_j) = 243² / 243 = 243`. On the complement of `P`,
the projections `R_i = Q_i - P` therefore act on a space of
dimension 2106 and have rank 648 and pair overlap 162.

## Exact witnesses

For every subset `A` of the seven labels of size at most three,
take as many diagonal coordinates as specified by the multiplicity for
that size. On those coordinates `R_i` is one if `i` belongs to `A`
and zero otherwise. Multiplicities `(202, 6, 52, 22)` and
`(27, 81, 27, 27)`, in order of increasing subset size, both give the
required dimension and rank and pair anchors. A distinct triple
overlap equals the multiplicity for its three-label subset, so the
triple overlap differs between these two witnesses.

A third witness uses diagonal multiplicities `(111, 18, 41, 24)`.
For every pair it adds four two-dimensional blocks in which the two
projections are onto `(1, 0)` and `(1/2, √3/2)` and all other
projections vanish. Each block contributes one to each participating
rank and `1/4` to the pair overlap. The trace of an alternating
product in the block is the squared pair overlap `1/16`. Thus the
total alternating trace `Tr(R_i R_j R_i R_j)` is `645/4` in this
witness and 162 in both diagonal witnesses.

All three examples are actual orthogonal projectors on the abstract
residual space. Adding the shared rank-81 direct summand reconstructs
the full rank and pair anchors. Every ordered-product Gram with entries
`Tr(U† V)` is positive semidefinite by the Hilbert–Schmidt inner
product. The script evaluates the 50-by-50 Gram indexed by the identity,
seven singleton words, and 42 ordered products with distinct labels.
The construction provides positivity for longer words too.

## Scope

The witnesses satisfy the tracial constraints and leave both the
distinct triple trace and the alternating fourth moment undetermined.
They do not impose the physical tensor-factor identities of the lifted
six-site projectors. For example, if `E_i` is the six-site projector
under `Q_i`, a physical family must have
`Tr_i(R_i) = (8/3) E_i` and
`Tr_i(R_j) = I - E_i/3` for `j ≠ i`.
A stronger relaxation should retain these labeled partial traces.

[Registration](../experiments/r04-projector-product-moments.manifest.json) ·
[Exact output](../experiments/r04-projector-product-moments.output.json)

Independent review pending.
