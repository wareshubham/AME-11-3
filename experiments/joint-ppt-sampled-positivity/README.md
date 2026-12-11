# Common pinned-center and sampled positivity tests

Start at 2e387299096dcdba3ebfc560603a4f43d38b7d99. Pin its 123 joint erasure–PPT coordinates. Combine the 34,435 pinned-center splits with the older 18,960 sampled-center splits, 284 reflection signs, 445 closures, and all 30,000 sampled equations. In the second stage also add all 3,960 signed single-site swap determinants. Keep the same tensor radii and seed 113006.

Check the original cone inequalities on entries fully determined by the pins. If none excludes the pins, attempt an exact completion in each stage using the previous polygon and secant fitter. Use the equation and pinned-split certificate as the numerical reference, anchored on sector numerator coordinates when those tests are present. Report an exact feasible assignment only after replaying the original split and closure inequalities, rows, radii and, when applicable, sector determinants. Record exact fixed-entry failures separately from numerical search failures. The two-site and Fourier Grams are outside this experiment.

One core and one numerical thread, 1 GiB and 270 seconds total, at most two 45-second LP calls. Build helpers as in the preceding experiments. From the root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 270s prlimit --as=1073741824 python3 -B experiments/joint-ppt-sampled-positivity/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-ppt-sampled.json /tmp/ame-ppt-sampled.json.gz

Archive the strongest exact witness, search results and independent checks.

## Verified outcome

One rational point on 64,865 coordinates preserves all 123 joint erasure–PPT moments. The independent replay verifies all 30,000 sampled equations, all 64,865 width bounds, 34,435 pinned-center splits, 18,960 older sampled-center splits, 284 reflection signs, 445 closures and 3,960 signed swap-sector determinants. Both fit stages produced an exact rational point. The published point is from the signed stage. All 694 fully pinned sector configurations pass both signs directly. [Exact witness](assignment.json.gz) · [Result and replay counts](result.json)

The proof and replay reuse Shub Ware's [reflection split-cone experiment](../six-copy-split-cones/README.md) and the [joint single-site sector fit](../joint-single-site-sectors/README.md), together with the [pinned-center lift](../joint-ppt-equations-splits/README.md). Common two-site, Fourier and pure-tensor feasibility remain open.

The gzip indices use the sorted union of nonconstant row keys, the pinned coordinates, split and closure diagonals, and signed-sector diagram keys. Missing indices are zero. The SHA-256 is be4b17e2e400812f7f214fe8eac35453adf0a3dc416d2ad2d6875b9d915eabc7. To replay without the optimizer, use the published report and assignment paths and append --verify.
