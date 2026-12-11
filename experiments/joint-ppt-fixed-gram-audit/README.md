# Exact reflection audit of the 123 pinned erasure and PPT moments

Input a27a3e9859baa8c4722cf133a53b9ef3e1b9f586, using the 123 keyed values at experiments/joint-erasure-ppt/result.json. The earlier sufficient LP could not lift these pins through the sampled positivity conditions. Test all pinned diagrams directly for a reflection square. For every pinned center, also test every vertex split with both halves containing at most six vertices. Reduce the two doubled diagonals using the frozen Schmidt rule. If a diagonal is not pinned, bound its squared magnitude by the optimized tensor-order radius. Within a two-by-two Gram, a nonnegative diagonal may attain at most its radius. A strict failure using this upper envelope rules out every completion of the fixed pins. An absent diagram carries no assumed value.

Use exact BigInt rational arithmetic, no seed, one JavaScript isolate, at most 90 seconds and 64,000 doubled networks. Apply separately coded raw vertex matching to replay the first failing split, and verify any upper radius needed by its exact vertex-order recurrence. Retain counts and the first exact certificate. Run from the root with:

    node experiments/joint-ppt-fixed-gram-audit/check.js experiments/joint-erasure-ppt/result.json

A failed fit or a passing fixed screen does not answer unrestricted feasibility.

The first invocation reached the registered 64,000-network cap. Increase only that cap to 120,000 for a complete run. The largest number of unordered splits of a 12-vertex diagram with both halves at most six is 462, so twice that times 123 is at most 113,652 doubled networks. Keep the 90-second limit and all other parameters.

The outward-envelope run found no violated split. Test a simultaneous rational completion of this finite split system by assigning each unpinned diagonal one inward positive radius. In this particular system every center is pinned, so increasing a free diagonal never worsens another split inequality. Use 577350269/10^9 for the odd-exponent factor and verify the squared radius exactly. Rebuild both matchings on every split using the independent raw-wire recipe. Use the explicit cut-size recurrence for each needed width as an independent check. This replay adds no new centers or splits and keeps the 90-second per-pass bound.
