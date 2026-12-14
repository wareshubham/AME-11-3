# Two-site projection lift with four-cut shared moments

Start at 4e901f1a284c27aae38ae81ec99acb4da359f59b. Audit its full sampled assignment against the 180 two-site projection Grams, initially using only available overlap coordinates. Independently verify the audit using the raw two-site networks and uncentered projection Gram. Hold the 896 Fourier, PPT and erasure shared moments of ccda4a0 fixed. Release other moments to fit all sampled equations, split Grams, reflection signs and closures, signed sectors, widths and two-site projections jointly. Use the archived anchored secant fitter and a 1/50 diagonal buffer, at most six calls with 45 seconds each. Seed 113006. Replay any recovered witness from raw networks.

One core, one thread, 1 GiB and 290 seconds. Reuse the archived mirror and width helpers.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=1073741824 python3 -B experiments/joint-four-cut-two-site/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-four-cut-two-site.json /tmp/ame-four-cut-two-site.json.gz

Archive exact outcome and bounded numerical failures. A failed search leaves the common finite relaxation open.

## Verified outcome

The preceding assignment at [4e901f1](../joint-reflection-cut-witness-lift/README.md) has 29 exact violations visible from assigned two-site overlaps. Twelve occur in fully specified projection Grams. The optimizer-free replay includes a fully specified example with an exact negative Schur complement from the raw uncentered Gram.

Releasing the other moments while preserving all 896 shared values yields a rational assignment on 65,099 coordinates. The five anchored recoveries have 23, 15, 6, 2 and 0 failed two-site projections. The last point passes all 180 uncentered projection Grams with strictly positive minimum slack in both copy classes. It simultaneously satisfies 30,000 sampled equation occurrences, 65,099 width bounds, 18,960 split Grams, 284 reflection signs, 445 closures and 3,960 signed-sector determinants. The earlier shared Fourier, erasure and PPT checks hold because their inputs are unchanged. [Exact witness](assignment.json.gz) · [Replay counts and baseline counterexample](result.json)

The centered fit and uncentered replay reuse Shub Ware's [two-site spectral projections](../six-copy-spectral-moments/README.md) and the [earlier joint projection fitter](../joint-ppt-two-site-positivity/README.md). The assignment is indexed by the sorted union of the preceding lift keys and the nonconstant two-site keys. Missing indices represent zero. The gzip SHA-256 is `6c169f6ce909abf7f64466ae79eeeb709b355acfbc4547313dec5942f721536e`. Append `--verify` to the registered command and substitute the two archived paths for an optimizer-free replay.

This establishes feasibility of the listed joint finite constraints. Realization by one pure tensor, with all 462 five-site marginals exactly maximally mixed, remains open.
