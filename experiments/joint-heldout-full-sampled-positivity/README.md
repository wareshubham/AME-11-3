# Joint equations and all archived positivity tests

Start at aa5e5866c0274ef330e0ad0fcb27d54c5769efb9. Preserve the 896 shared values. Impose both 30,000-occurrence samples, width bounds, the 126,422 shared-center splits, the original sampled reflection and split conditions, all 3,960 signed sectors and all 180 two-site projections. Use the exact two-site point from 5842801 as the first anchor for scaled L1 distance on its projection coordinates, including the diagonals. Reuse the clipped buffer, archived signed-sector cushion and projection supports with relative padding 1/50. Recover rational coordinates through both equation samples. Compare the exact two-site baseline and independently replay the full original positivity suite and the held-out counterexample networks. The second seed contributes equations only.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds. At most five LP calls of 45 seconds each within that wall budget.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-heldout-full-sampled-positivity/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-heldout-full.json /tmp/ame-heldout-full.json.gz

Retain exact completion and replay or bounded diagnostics. Numerical failure is inconclusive.

## Verified outcome

One rational assignment on 143,972 coordinates preserves the 896 shared Fourier, erasure and PPT values. It satisfies all 60,000 sampled equation occurrences and all magnitude bounds. On that same assignment, the independent replay checks all 126,422 shared-center splits, 18,960 ordinary split Grams, 284 reflection signs, 445 closures, 3,960 signed-sector determinants and 180 two-site projections. Both copy classes have positive minimum two-site slack. The two published held-out counterexample networks reduce independently to equations with zero residual on this point. [Exact assignment](assignment.json.gz) · [Replay counts and fit diagnostics](result.json)

The first exact recovery missed one two-site projection. Adding one supporting inequality and retaining proximity to that recovery gave a point satisfying all original checks on the second iteration. The fit reuses the [expanded two-site search](../joint-expanded-split-two-site/README.md), the [held-out width replay](../joint-heldout-width-lift/README.md) and Shub Ware's [raw projection evaluator](../six-copy-spectral-moments/README.md).

The gzip indices follow the sorted union of the earlier expanded two-site keys and all nonconstant keys of the second equation sample. Missing indices represent zero. The SHA-256 is `301e010c3ad011e7fe82794d8cbd0fd1d32fbef307ce8348595c63029289a59f`. Append `--verify` to the registered command and use the published report and assignment paths for an optimizer-free replay. Positivity tests newly centered on the second sample and pure-state realization remain open.
