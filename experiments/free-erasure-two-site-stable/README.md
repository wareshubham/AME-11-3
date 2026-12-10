# Stabilized two-site projection lift

Start at 772fe6a7be8953f2188befd01aaacbb561899838. Keep the 105 erasure coordinates fixed and retain the same six-copy equations, reflection and signed sector constraints, and all 180 two-site projection conditions. The preceding bounded run released its displacement objective after the first round and moved the failing projections among the cut centers. In this run keep proximity to the last exact iterate as the objective at every round. Use the exact centered quadratic slacks to update buffered supporting directions with a 1/50 relative diagonal buffer. Allow up to eight 45-second LP calls within a 280-second wall budget, one core, one numerical thread, and a 1 GiB memory cap. The original seed is 113006 and no new random sample is used.

Use the previous experiment's setup commands and helpers, substituting this directory's run.py and fresh output paths. Record the numerical and exact outcomes. Independently replay the original equations, reflection and sector determinants and all 180 uncentered Gram projections for any recovered candidate. A search failure alone leaves feasibility open.

## Verified outcome

Five rational recoveries gave 27, 17, 6, 5 and 0 failed two-site projections, in order. The last assignment simultaneously satisfies all 180 projection Grams with strictly positive minimum slack in both copy classes. The independent replay also verified all 30,000 sampled equations, 64,737 width bounds, 18,960 split Grams, 284 reflection signs, 445 closure inequalities and 3,960 signed single-site determinants, with all 105 erasure coordinates preserved. [Exact assignment](assignment.json.gz) · [Recovery and replay](result.json)

The supporting-cut update and the uncentered Gram replay reuse Shub Ware's [prior spectral and projection work](../six-copy-spectral-moments/README.md). The stabilized fit establishes feasibility in this finite fixed section. Shared Fourier and PPT conditions and pure-tensor realization remain open.

The archive uses the previous two-site experiment's ordering. Indices represent the sorted union of the reflection-lift keys and the nonconstant two-site diagram keys. Missing indices represent zero. The gzip SHA-256 is d3148bc24a509b010e8bbe6e361a920d31afb5b9d5e42b06c29048ce9f08ecd8. To replay without optimization, append --verify to the registered command and substitute the published result and assignment paths.
