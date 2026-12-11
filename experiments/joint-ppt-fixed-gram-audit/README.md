# Exact reflection audit of the 123 pinned erasure and PPT moments

Input a27a3e9859baa8c4722cf133a53b9ef3e1b9f586, using the 123 keyed values at experiments/joint-erasure-ppt/result.json. The earlier sufficient LP could not lift these pins through the sampled positivity conditions. Test all pinned diagrams directly for a reflection square. For every pinned center, also test every vertex split with both halves containing at most six vertices. Reduce the two doubled diagonals using the frozen Schmidt rule. If a diagonal is not pinned, bound its squared magnitude by the optimized tensor-order radius. Within a two-by-two Gram, a nonnegative diagonal may attain at most its radius. A strict failure using this upper envelope rules out every completion of the fixed pins. An absent diagram carries no assumed value.

Use exact BigInt rational arithmetic, no seed, one JavaScript isolate, at most 90 seconds and 64,000 doubled networks. Apply separately coded raw vertex matching to replay the first failing split, and verify any upper radius needed by its exact vertex-order recurrence. Retain counts and the first exact certificate. Run from the root with:

    node experiments/joint-ppt-fixed-gram-audit/check.js experiments/joint-erasure-ppt/result.json

A failed fit or a passing fixed screen does not answer unrestricted feasibility.

The first invocation reached the registered 64,000-network cap. Increase only that cap to 120,000 for a complete run. The largest number of unordered splits of a 12-vertex diagram with both halves at most six is 462, so twice that times 123 is at most 113,652 doubled networks. Keep the 90-second limit and all other parameters.

The outward-envelope run found no violated split. Test a simultaneous rational completion of this finite split system by assigning each unpinned diagonal one inward positive radius. In this particular system every center is pinned, so increasing a free diagonal never worsens another split inequality. Use 577350269/10^9 for the odd-exponent factor and verify the squared radius exactly. Rebuild both matchings on every split using the independent raw-wire recipe. Use the explicit cut-size recurrence for each needed width as an independent check. This replay adds no new centers or splits and keeps the 90-second per-pass bound.

## Verified outcome

All 36 detected reflection squares are nonnegative. The audit tested 34,435 splits, including 32,463 whose two diagonals were already pinned. One shared rational choice for the other 418 terminal coordinates passes all 34,435 split Gram inequalities. Each unpinned diagonal uses its positive inward width radius. The program reproduces the same assignment whenever a terminal occurs more than once and checks every squared radius exactly.

The verification reconstructs the ordinary doubled network by rewiring the internal links. The independent check follows the original or reverse edge from each retained vertex and otherwise joins it to its reflected copy. Both reductions agree on every cut. For each of the 418 new coordinates, the optimized width exponent agrees with the separate recurrence computed from explicit edge counts across all vertex subsets.

This proves compatibility of the pinned values with these split Grams and their individual diagonal bounds. The sampled equality system has a separate common completion. Those two certificates may choose different unpinned values, so exact compatibility of the equations and Gram constraints together remains open. The archived sufficient-model fit gives no exact obstruction. [Exact counts](result.json) · [Sampled equation lift](../joint-erasure-ppt-contraction-lift/README.md)

The reflection construction follows Shub Ware's [split-Gram work](../six-copy-split-cones/README.md), with the [tensor-order width bound](../six-copy-order-bounds/README.md) used for the rational completion.
