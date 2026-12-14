# Full sampled reflection lift of the four-cut witness

Start at ccda4a064aa84a8d7b856aeb5ff91e19cac450e2. Hold its 896 exact shared values fixed and release the omitted moments. Reuse the seed 113006, sampled rows, reflection and width evaluators, secant fitter, and optimizer-free replays from joint-supported-full-positivity. Run the exact outward audit first. If it excludes a row, verify one short raw signed network and every bound needed for its contradiction. Otherwise try one 45-second LP for full sampled reflection, then one 45-second LP adding all signed sectors. Archive exact exclusion or completion and any numerical failures. Full sampled scope means 30,000 row occurrences, 18,960 split Grams, 284 reflection squares and 445 closures. The signed pass also includes 3,960 determinants. Two-site checks are outside the run.

One core, one thread, 1 GiB and 270 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 270s prlimit --as=1073741824 python3 -B experiments/joint-reflection-cut-witness-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-four-cut-lift.json /tmp/ame-four-cut-lift.json.gz
