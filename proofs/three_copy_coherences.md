# An exact positive three-copy extension for the AME(11,3) marginals

A positive, trace-one operator on three copies of eleven qutrits exists with support in the globally copy-symmetric subspace and with the identity marginal on every five sites. The operator is an explicit mixture of 58 positive generators. This proves feasibility of the three-copy relaxation with those constraints. The unrestricted pure-state question also requires a condition relating the three copies, such as separability across the copies.

## Positive generators

Use the local spaces \((T,A,+,-)\) of dimensions \((10,1,8,8)\) from the [joint-projector calculation](three_copy_relaxation.md). Choose bases of the two charged spaces so that the local swap exchanges corresponding basis vectors. On a prescribed pattern of symmetric, antisymmetric and charged sites, this identifies each charge word with a vector in the tensor product of the two-dimensional charge labels, tensored with local multiplicity spaces of dimensions \(10\), \(1\) and \(8\), respectively. We put normalized identities on those multiplicity spaces.

Let \(w\) be a word of length eleven in the local labels. Require its total count difference \(n_+-n_-\) to vanish modulo 3. If it has charged sites, define
\[
g_w=|w\rangle+(-1)^{n_A}|\bar w\rangle,
\]
where \(\bar w\) exchanges both charges everywhere. If it has no charged sites, require \(n_A\) even and use \(g_w=|w\rangle\). These vectors are fixed by the global cycle and global swap. Each generator is a normalized projector onto \(g_w\) or onto \(g_w\pm g_v\) for distinct orbits with the same local multiplicity spaces, tensored with the normalized identities described above. Finally average over all site permutations. These operations preserve positivity, unit trace, and support in the globally copy-symmetric subspace.

The [certificate](../certificates/three_copy_coherences.json) specifies each generator by counts of the six site types
\[
 (T,T), (A,A), (+,+), (+,-), (-,+), (-,-)
\]
in the ordered pair \((w,v)\). A sign of zero denotes a single orbit. A sign of \(\pm1\) denotes the corresponding superposition. Any ordered pair realizing these counts is sufficient, since site averaging removes its ordering. All 58 weights are positive rationals and sum to one. There are 48 two-orbit generators.

## Exact marginal verification

For a normalized generator before site averaging, expand the projector as a signed sum of matrix elements between two charge words in the same local multiplicity spaces. Tracing out a complement annihilates every term whose words disagree somewhere in that complement. Otherwise it leaves the corresponding pair on the retained sites, with unit trace factors from the complementary multiplicity spaces.

For fixed observed pair counts \(k\), the solver sums these coefficients over all five-site subsets. A full pair with counts \(n\) contributes \(\prod_j\binom{n_j}{k_j}\) times its coefficient if the two observed mismatch counts equal the two full mismatch counts. It contributes zero otherwise. After site averaging, divide the result by \(\binom{11}{5}\binom{5}{k}\) to recover the coefficient of any fixed observed pair with counts \(k\). For a diagonal entry the identity target in this normalized basis is the product of five local dimension factors \(d_j/27\). Off-diagonal coefficients have target zero.

The [verifier](../experiments/three_copy_coherences.py) checks all 252 observed pair-count equations using exact rational arithmetic. Unlike the solver, it enumerates each of the 462 five-site subsets directly and checks whether the pair agrees on the complement. This also checks the complement-agreement rule that was missing in the initial numerical run. The resulting positive operator has marginal \(I/27^5\) on every such subset.

## Reproduction

Run from the repository root. Verification uses Python's standard library.

```sh
python experiments/three_copy_coherences.py --verify certificates/three_copy_coherences.json
```

The certificate verifies the relaxed extension. It does not impose positivity after partial transpose or separability between copies. The unrestricted AME(11,3) question remains open.
