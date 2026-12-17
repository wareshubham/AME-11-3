# Joint equations and all archived positivity tests

Start at aa5e5866c0274ef330e0ad0fcb27d54c5769efb9. Preserve the 896 shared values. Impose both 30,000-occurrence samples, width bounds, the 126,422 shared-center splits, the original sampled reflection and split conditions, all 3,960 signed sectors and all 180 two-site projections. Use the exact two-site point from 5842801 as the first anchor for scaled L1 distance on its projection coordinates, including the diagonals. Reuse the clipped buffer, archived signed-sector cushion and projection supports with relative padding 1/50. Recover rational coordinates through both equation samples. Compare the exact two-site baseline and independently replay the full original positivity suite and the held-out counterexample networks. The second seed contributes equations only.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds. At most five LP calls of 45 seconds each within that wall budget.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-heldout-full-sampled-positivity/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-heldout-full.json /tmp/ame-heldout-full.json.gz

Retain exact completion and replay or bounded diagnostics. Numerical failure is inconclusive.
