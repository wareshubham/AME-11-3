# Weight enumerators
Start with exact sector-length binomial inversion (baseline.py). Nonnegative sectors are necessary, not sufficient; investigate shadow and stronger constraints.

## Exact two-copy shadow result

Run `python -B research/weight_enumerators/shadow.py` from the repository
root. The [registration](../../experiments/r04-exact-shadow.manifest.json)
records the base commit and exact hashes of the two Python sources.
The [output](../../experiments/r04-exact-shadow.output.json) records all
coefficients and controls.

The local swap expansion and the reversed, normalized weight-enumerator
transform agree exactly. All twelve sector lengths and all twelve shadow
coefficients are nonnegative at AME(11,3). The two-qutrit Bell control
has probabilities `[2/3, 0, 1/3]`. The four-qubit AME purity profile
has all-antisymmetric coefficient `-1/32`. The hypothetical seven-qubit
profile passes both checks, whereas the separate seven-qubit projector
argument proves nonexistence. Independent review is pending.

## Next hypothesis

Test whether overlapping six- and seven-site marginal projector identities
yield a contradiction for unrestricted pure states. For a subset `S` of
size six or seven, set `P_S = 3^(11-|S|) rho_S`. The Schmidt spectrum
requires `P_S^2 = P_S`, with ranks 243 and 81 respectively. For a six-site
subset `T` of a seven-site subset `S`, require
`Tr_(S\\T)(P_S) = P_T/3`. For a five-site subset `U` of a six-site
subset `T`, require `Tr_(T\\U)(P_T) = I_U`. These constraints retain
operator information beyond the two-copy shadow coefficients.

## Exact overlapping-projector shadow result

The [registration](../../experiments/r04-projector-overlap.manifest.json)
and [output](../../experiments/r04-projector-overlap.output.json) record
the bounded experiment. All 15,360 expectations from 120 unordered
projector pairs and 128 local swap patterns are strictly positive.
The minimum unnormalized expectation is `27/8`, for two copies of the
seven-site projector with all seven sites antisymmetric. The test gives
no contradiction for AME(11,3). Independent review is pending.

### Why the test applies

On a seven-site set `S`, write `P = 81 rho_S` and
`Q_i = (243 rho_(S minus i)) tensor I_i`. Both are orthogonal projectors
by the assumed Schmidt spectra. Write `E_i = 243 rho_(S minus i)`.
Then `Tr_i P = E_i/3`, so
`Tr[(I-Q_i)P] = Tr[(I-E_i)E_i]/3 = 0`. Since both factors are positive,
`P` has range contained in `Q_i`. Thus `P`, `Q_i-P`, and `I-Q_i`
are positive orthogonal projectors individually.

For each pair of lifted marginals with supports `T,U` inside `S`,
a swap on `A` gives the trace overlap of their reductions to `A`.
Tracing out identity factors outside `A` contributes one factor of
`3` per site of `S minus (A union T)` and `S minus (A union U)`.
Identity factors inside `A` give one factor of `3` per site outside
`T union U`. On the common support `A intersect T intersect U`, the
two reductions coincide, so the remaining factor is the purity of
that marginal. Finally, expand each local swap projector as
`(I plus or minus swap)/2` and sum with the corresponding signs.
Each coefficient is the expectation of a positive operator against
a positive tensor product and must be nonnegative.

### Follow-up hypothesis

Test constraints on products of three distinct lifted six-site projectors.
Begin with `Tr(Q_i Q_j Q_k)` and the Gram matrix of ordered products
`Q_i Q_j`. Use exact ranks, pair overlaps, and the common subprojector
to identify which trace moments are forced and which remain variables.

## Additional Weyl-branch research

The baseline computes the sector lengths by exact binomial inversion. The [initial three-copy tests](../../proofs/three_copy_relaxation.md) verify feasibility of the joint-projector probabilities and exclude an extension model with only global-flip coherences. An [exact positive extension](../../proofs/three_copy_coherences.md) with additional coherences shows that global symmetry and the five-site marginal constraints are feasible together. The [partial-transpose screen](../../proofs/three_copy_ppt_screen.md) excludes the extension and the one- and two-orbit generator cone under a family of product-vector tests. A [larger exact extension](../../proofs/three_copy_ppt_pricing.md) passes all those tests. Its [full partial transpose](../../proofs/three_copy_ppt_blocks.md) has an exact negative minor. The [full symmetry-reduced SDP](../../proofs/three_copy_ppt_sdp.md) has 303 blocks of size at most six. Numerical candidates are nearly singular and have failed exact PSD verification. The [copy-factorization identities](../../proofs/three_copy_factorization.md) reduce the affine search to 24 dimensions. An [exact PPT extension](../../proofs/three_copy_factorized_sdp.md) satisfies the strengthened affine system. The unrestricted pure-state question remains open.

## Exact projector product moments

Three explicit block constructions satisfy the seven-projector tracial
relaxation, including the shared rank-81 projector, all pair overlaps,
and positivity of the ordered-product Gram. The distinct triple trace
and the alternating fourth moment vary between the constructions.
The next test should retain labeled partial traces of the residual
projectors. [Proof and exact witnesses](../../proofs/projector-product-moments.md)
