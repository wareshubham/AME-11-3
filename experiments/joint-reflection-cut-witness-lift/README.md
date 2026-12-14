# Full sampled reflection lift of the four-cut witness

Start at ccda4a064aa84a8d7b856aeb5ff91e19cac450e2. Hold its 896 exact shared values fixed and release the omitted moments. Reuse the seed 113006, sampled rows, reflection and width evaluators, secant fitter, and optimizer-free replays from joint-supported-full-positivity. Run the exact outward audit first. If it excludes a row, verify one short raw signed network and every bound needed for its contradiction. Otherwise try one 45-second LP for full sampled reflection, then one 45-second LP adding all signed sectors. Archive exact exclusion or completion and any numerical failures. Full sampled scope means 30,000 row occurrences, 18,960 split Grams, 284 reflection squares and 445 closures. The signed pass also includes 3,960 determinants. Two-site checks are outside the run.

One core, one thread, 1 GiB and 270 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 270s prlimit --as=1073741824 python3 -B experiments/joint-reflection-cut-witness-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-four-cut-lift.json /tmp/ame-four-cut-lift.json.gz

## Verified outcome

An exact rational assignment on 65,032 coordinates extends all 896 pinned values from [ccda4a0](../joint-reflection-cuts-feasibility/result.json). It satisfies all 30,000 sampled equation occurrences, including 5,940 nonzero rows, and all 65,032 magnitude bounds. The raw replay checks 18,960 split Grams, 284 reflection square signs, 445 closures and 3,960 signed-sector determinants. Since the pinned coordinates are unchanged, the Fourier, erasure, PPT and four projected reflection checks of the earlier witness hold on this same assignment. [Replay counts](result.json)

The outward audit tightened 393 diagonal bounds and excluded zero rows. Both LP searches recovered rational assignments. The archived assignment is from the signed pass. Its SHA-256 is `e7424f22bd0ba2e5ca9a346235741694d10124bff56623c8a20f3ad6aad64ef9`. Replay with the registered command, using the paths to [result.json](result.json) and [assignment.json.gz](assignment.json.gz) and appending `--verify`.

The replay uses the raw sampled network reductions and signed-sector checks from [the earlier full lift](../joint-supported-full-positivity/README.md). The finite certificate leaves the unrestricted existence question open. The two-site constraints have yet to be joined to this assignment.
