# Common pinned-center and sampled positivity tests

Start at 2e387299096dcdba3ebfc560603a4f43d38b7d99. Pin its 123 joint erasure–PPT coordinates. Combine the 34,435 pinned-center splits with the older 18,960 sampled-center splits, 284 reflection signs, 445 closures, and all 30,000 sampled equations. In the second stage also add all 3,960 signed single-site swap determinants. Keep the same tensor radii and seed 113006.

Check the original cone inequalities on entries fully determined by the pins. If none excludes the pins, attempt an exact completion in each stage using the previous polygon and secant fitter. Use the equation and pinned-split certificate as the numerical reference, anchored on sector numerator coordinates when those tests are present. Report an exact feasible assignment only after replaying the original split and closure inequalities, rows, radii and, when applicable, sector determinants. Record exact fixed-entry failures separately from numerical search failures. The two-site and Fourier Grams are outside this experiment.

One core and one numerical thread, 1 GiB and 270 seconds total, at most two 45-second LP calls. Build helpers as in the preceding experiments. From the root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 270s prlimit --as=1073741824 python3 -B experiments/joint-ppt-sampled-positivity/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-ppt-sampled.json /tmp/ame-ppt-sampled.json.gz

Archive the strongest exact witness, search results and independent checks.
