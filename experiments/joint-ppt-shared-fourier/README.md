# Shared four-copy Fourier feasibility in the joint erasure–PPT section

Start at e77d9cd89f2466b812386a1e0c692c5d36d2c249. Use Shub Ware's 818-coordinate shared-boundary model and all 2,048 frequency blocks. Hold the overlap with the 123 verified erasure–PPT moments fixed. Audit the existing joint two-site witness wherever a Fourier principal submatrix is wholly determined. Then test whether the 818 moments can satisfy the Fourier blocks and individual order radii with the shared pins fixed. Project the 30,000 sampled equations onto the union of the Fourier coordinates and the erasure–PPT pins using independently checked outward width radii for absent terms. Attempt the Fourier fit with those projected rows. If it fails to recover a certificate, try the Fourier fit without the projected rows to localize the result.

Use seed 113006 for the archived row ordering, no new random sample, one core and one numerical thread, 1 GiB memory and 270 seconds total. Use Clarabel 0.11.1 only to propose a point or separator. Verify candidates by raw gluing and exact principal minors or exact outward bounds on rational positive factors. Treat numerical failures as inconclusive. Replay any projected equations claimed for a common point.

Build the same mirror and width helpers as in the preceding fit. From the root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 270s prlimit --as=1073741824 python3 -B experiments/joint-ppt-shared-fourier/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-ppt-fourier.json

The other positivity constraints still have to hold on a common extension. Archive exact findings and numerical outcomes.

## Verified obstruction to the fixed section

The archived two-site witness violates 600 shared Fourier masks on wholly specified principal submatrices. The raw permutation replay independently reconstructs a negative scalar diagonal at mask 30 with value -409317879671198879/76946013787500000000000.

A stronger obstruction applies to every completion of the fixed section. The 123 erasure–PPT pins share 45 entries with the 818-coordinate Fourier model. A sum of 320 positive Fourier block tests and three projected linear forms has exact upper bound

    -281897666648969113216599572153/6075000000000000000000000000000

under the pins and outward width bounds. The upper bound remains strictly negative after discarding all projected rows:

    -281897662420043120752224572153/6075000000000000000000000000000

The replay recomputes the Fourier affine coefficients by independently gluing the raw diagrams and summing the signed binomial counts. In a feasible section each Fourier contribution is nonnegative since its multiplier is a rational Gram factor times its transpose. The exact negative envelope therefore excludes the common Fourier section with the 45 shared pins, even when every other moment may vary. [Exact factors and audit](result.json)

The underlying Fourier families, width model and dual proposal follow Shub Ware's [shared-boundary work](../four-copy-shared-boundary/README.md). The first invocation stopped when the independent audit encountered an omitted zero in the sparse incumbent. The corrected audit restores zeros only at assigned indices. Run the registered command with --verify and the archived report to check both certificates without solving. The free joint Fourier, erasure and PPT problem remains open.
