# A three-copy extension passing the partial-transpose product tests

The [certificate](../certificates/three_copy_ppt_product_extension.json) gives a positive, globally copy-symmetric extension satisfying every five-site marginal and all 364 product-vector inequalities from the [partial-transpose screen](three_copy_ppt_screen.md). Its weights and the tests are verified exactly. The product tests do not impose full positive semidefiniteness of the partial transpose.

## Orbit blocks

Fix counts \((t,a,r)\) for symmetric, antisymmetric and charged sites, in that order. Put the multiplicity spaces in their normalized identity states as in the [positive extension construction](three_copy_coherences.md). In the \(r\) charged positions, a bit mask denotes the positions carrying the plus label. The remaining positions carry the minus label. We use only charge-zero masks, with \(2\operatorname{popcount}(w)-r\equiv0\pmod3\).

For \(r>0\), each global swap orbit has two masks. Choose the representative whose first charged site is plus and form
\[
 g_w=|w\rangle+(-1)^a|\bar w\rangle .
\]
When \(r=0\) there is one representative and the block is allowed only for even \(a\). The vectors \(g_w\) are orthogonal and span the global cycle and swap fixed subspace on the charge-label factors. Any real integer linear combination of them gives an explicit positive generator by taking the normalized projector onto that vector and averaging over site permutations. The certificate mixes 102 such generators. Its largest superposition uses 341 orbits.

## Search and verification

A linear program starts with the one- and two-orbit generators. When that program is infeasible, a numerical dual defines a real symmetric matrix in each invariant charge block. A negative eigenvalue identifies a superposition on which the dual is negative. The search rounds such eigenvectors to integer coefficients and adds their projectors as new columns. One round added 32 columns, after which the solver found a feasible support. This search procedure is only used to select vectors and a support for the rational weights.

The verifier expands the integer-coefficient projectors, uses exact squared norms, and checks that the positive rational weights sum to one. It verifies all 252 five-site pair-count equations and all 364 product inequalities. Site averaging makes these count equations sufficient for every choice of the 462 five-site subsets. Of the 364 product expectations, 226 vanish and 138 are strictly positive.

For independence from the compressed search computation, verification expands every orbit into literal words and counts all ordered bra and ket pairs. It compares these integer coefficients and the vector norms with the bit-mask calculation. The rational checks then use the complement-agreement rule for marginals and the integer product-polynomial coefficients for the partial transpose.

Run from the repository root. NumPy is required for the verifier. SciPy and SymPy are needed only to repeat the search.

```sh
python experiments/three_copy_ppt_pricing.py --verify certificates/three_copy_ppt_product_extension.json
```

This certificate establishes feasibility of the product-test relaxation even though the one- and two-orbit cone is infeasible. Full PPT additionally tests vectors that need not factor over sites. An [exact negative principal minor](three_copy_ppt_blocks.md) shows that this witness fails full PPT. The [factorized SDP](three_copy_factorized_sdp.md) later produced a different witness that passes full PPT. AME(11,3) existence remains open.
