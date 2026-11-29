# A rational witness for the factorized three-copy PPT relaxation

The [exact witness](../certificates/three_copy_factorized_ppt_extension.json) gives a positive, normalized, globally copy-symmetric operator on three copies of eleven qutrits. It is positive after partial transpose across one full copy and satisfies both the five-site identity marginals and the stronger mixed-copy [factorization equations](three_copy_factorization.md).

The coefficients are the 151 rational signed-orbit weights in the order defined by the [full PPT model](three_copy_ppt_sdp.md). The model places normalized identities on the local multiplicity spaces and uses spin blocks for the non-scalar charge variables. All transposed blocks are tested, including off-diagonal coherences that were invisible to the product-vector tests.

## Recovery and exact checks

The 24-free-parameter affine system permits exact common-kernel elimination. The search removed 95 dimensions summed over all blocks and solved the remaining scaled cones. The numerical scaled margin was about \(-4.9\times10^{-12}\), so its sign alone did not decide feasibility. Reconstructing the signed-orbit weights as rationals produced a point that passes the unreduced model.

The verifier checks all 2,016 equations, including the 252 ordinary five-site equations and the 1,764 factorization equations. It tests each of the 303 original or transposed PSD blocks by exact rational elimination. A separate determinant calculation verifies all 1,241 nonempty principal minors. Direct summation of the diagonal weights gives trace one. Two implementations of the partial-transpose transform agree exactly on all 4,368 pair-count patterns, including the vanishing of the odd-parity entries that are omitted from the PSD blocks.

Run from the repository root. The principal-minor check uses SymPy.

```sh
python experiments/three_copy_factorized_sdp.py   --verify certificates/three_copy_factorized_ppt_extension.json   --principal-minors
```

The witness certifies the positive, fully PPT three-copy relaxation with copy factorization. These constraints do not supply a pure-state construction or a separable decomposition into three identical copies. The AME(11,3) question remains open.
