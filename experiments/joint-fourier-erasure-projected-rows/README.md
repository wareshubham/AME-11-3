# Joint Fourier, erasure and PPT with projected sampled equations

Start at 7aacae03be728b41f5a38c8795627675be763619. Keep the full 896-coordinate Fourier, erasure and PPT relaxation from 4a0ed4e. Release all nonconstant values. Regenerate the 30,000 sampled antisymmetrizer rows at seed 113006. Project each onto the 896 coordinates using outward magnitude radii for its absent terms. Identify the two four-copy coordinates in the verified sampled equality before fitting, so rational recovery preserves the equality exactly. Include all nonredundant projected inequalities. If recovery fails, try the equality alone within the same budget.

Use Clarabel 0.11.1 only for a proposal. Verify rational candidates by exact raw Fourier, spectral, erasure and PPT replay, exact width checks, exact projected row substitution and independent reconstruction of the shared equality. An unsuccessful numerical run does not establish infeasibility. The full unprojected rows and associated higher-copy Gram constraints are outside this reduced experiment.

Use one CPU core and one library thread, 1 GiB and 270 seconds total, with no new seed. Build the width helper as in the preceding experiments. Run from the root:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 270s prlimit --as=1073741824 python3 -B experiments/joint-fourier-erasure-projected-rows/run.py /tmp/ame-two-lift-widths /tmp/ame-free-fourier-rows.json

Archive the exact certificate and numerical outcomes.

## Verified outcome

One rational assignment on 896 coordinates passes the Fourier, erasure and PPT model, the exact shared equality and all 146 retained projected inequalities. The two four-copy entries identified by sampled row 327 have one shared variable in the fit. Exact rational reconstruction at denominator 10^9 passes all checks.

The optimizer-free replay recomputed the projected width envelope for each of the 2,864 sampled row occurrences touching the chosen coordinates. All pass, including all 71 fully determined row occurrences. Independently, raw Fourier gluing verifies the 2,048 labeled blocks via 9,920 principal minors. The same values pass all 303 three-copy positivity blocks, 139 erasure minors, 360 earlier spectral blocks, and all 896 width bounds. [Exact assignment](result.json)

This uses the [joint free model](../joint-free-fourier-erasure-ppt/README.md), the [sampled equality replay](../joint-fourier-erasure-ppt-equation-lift/README.md), and Shub Ware's [shared Fourier construction](../four-copy-shared-boundary/README.md). To replay without optimization, append --verify to the command and use the published result.json. A completion to the full sampled equations still requires one consistent value for each omitted moment across all rows.
