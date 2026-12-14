# Two-site projection lift with four-cut shared moments

Start at 4e901f1a284c27aae38ae81ec99acb4da359f59b. Audit its full sampled assignment against the 180 two-site projection Grams, initially using only available overlap coordinates. Independently verify the audit using the raw two-site networks and uncentered projection Gram. Hold the 896 Fourier, PPT and erasure shared moments of ccda4a0 fixed. Release other moments to fit all sampled equations, split Grams, reflection signs and closures, signed sectors, widths and two-site projections jointly. Use the archived anchored secant fitter and a 1/50 diagonal buffer, at most six calls with 45 seconds each. Seed 113006. Replay any recovered witness from raw networks.

One core, one thread, 1 GiB and 290 seconds. Reuse the archived mirror and width helpers.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=1073741824 python3 -B experiments/joint-four-cut-two-site/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-four-cut-two-site.json /tmp/ame-four-cut-two-site.json.gz

Archive exact outcome and bounded numerical failures. A failed search leaves the common finite relaxation open.
