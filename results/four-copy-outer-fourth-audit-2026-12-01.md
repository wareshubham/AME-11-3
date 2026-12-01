# Exact outer fourth-moment audit of three aggregate laws

The [paired-swap identity](../proofs/outer-fourth-paired-swaps.md) forces every AME(11,3) aggregate law to give a normalized outer fourth moment in \([1/6,1/3]\). Two of the three exact laws from the [uncoupled active-Haar search](four-copy-haar-active-2026-12-01.md) exceed the upper bound. The third passes this particular test and fails the independently established seven-site Haar inequality.

| Aggregate law | Exact enclosure for the normalized outer fourth moment | Outer fourth-moment test |
|---|---:|---|
| Round 1 | [7.476169263593, 7.476169263594] | Excluded |
| Round 2 | [4.331429118174, 4.331429118175] | Excluded |
| Round 3 | [0.235246813371, 0.235246813372] | Passes |

The enclosures are outward rational roundings of values computed from exact recovered keys and weights. Independent enumeration of the five-site sign subsets matched all coefficients on the 10,282 detailed columns and the 753 aggregate columns. Replaying all three original bases with that independent formula reproduced every verdict. [Original replay](../experiments/four-copy-outer-fourth-audit-2026-12-01/result.json) · [Independent replay](../experiments/four-copy-outer-fourth-audit-2026-12-01/independent-verification.json)

The frozen audit took 27.454 seconds and 127,232 KiB peak RSS. The independent replay took 29.148 seconds and 128,136 KiB peak RSS. Both exited successfully. [Registration and scope](../experiments/four-copy-outer-fourth-audit-2026-12-01.manifest.json)
