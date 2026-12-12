# Full sampled equation lift of the projected 896-moment witness

Start at 009db094e6ed3a3a79f973554010b822d5a689c5. Pin its 896 verified joint moments. Use the frozen seed 113006 and all 30,000 sampled equations. Seek one rational assignment to the omitted coordinates within the individual width radii. Use the archived common-equation solver, with its inward-radius LP proposal and exact sparse reconstruction. If a candidate fails, test a rational row-combination separator against the exact outward width bounds. A numerical result alone is inconclusive.

One core and numerical thread, 1 GiB, 220 seconds, no added seed. Build the width helper as in the preceding experiments. From repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 220s prlimit --as=1073741824 python3 -B experiments/joint-fourier-projected-witness-lift/run.py /tmp/ame-two-lift-widths /tmp/ame-joint-projected-lift.json /tmp/ame-joint-projected-lift.json.gz

Replay any completion by exact row substitution and squared width checks with the pinned values preserved. Replay any separator using the signed row and vertex-order checks. The split, swap and two-site lift remains outside this experiment.

## Exact obstruction

No assignment to the omitted moments can extend the archived projected witness through all sampled equations. A rational combination of 77 sampled rows cancels every omitted moment exactly. The resulting identity involves 11 pinned moments and the constant term. Its residual at the archived witness is -1674047/4000000. This identity has third-copy terms and a constant term, so it adds a constraint beyond the previously enforced four-copy equality. Its certificate does not require a magnitude envelope on any omitted term.

The solver proposed the multipliers. The optimizer-free replay independently reduced all 77 raw signed row networks and substituted their exact rational coefficients. Combining them before taking any envelopes is essential. Every individual projected row passed in the previous experiment. [Exact row combination and derived identity](result.json)

Any feasible candidate must move at least one of the participating moments by at least 41851175/12492820324 of its outward width radius, about 0.335 percent. This follows by bounding the change of the exact identity by the sum of its weighted radii. The exclusion covers this fixed assignment. The joint model with its moments free remains open.

The computation reuses Shub Ware's [six-copy sampler](../six-copy-contractions-2026-12-08/README.md) and the [common-equation fitter](../free-erasure-common-equations/README.md). Use --verify and the archived result path to check the certificate without optimization. The gzip path is unused when verifying this separator.
