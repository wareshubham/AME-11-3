# Joint Fourier, erasure and PPT with projected sampled equations

Start at 7aacae03be728b41f5a38c8795627675be763619. Keep the full 896-coordinate Fourier, erasure and PPT relaxation from 4a0ed4e. Release all nonconstant values. Regenerate the 30,000 sampled antisymmetrizer rows at seed 113006. Project each onto the 896 coordinates using outward magnitude radii for its absent terms. Identify the two four-copy coordinates in the verified sampled equality before fitting, so rational recovery preserves the equality exactly. Include all nonredundant projected inequalities. If recovery fails, try the equality alone within the same budget.

Use Clarabel 0.11.1 only for a proposal. Verify rational candidates by exact raw Fourier, spectral, erasure and PPT replay, exact width checks, exact projected row substitution and independent reconstruction of the shared equality. An unsuccessful numerical run does not establish infeasibility. The full unprojected rows and associated higher-copy Gram constraints are outside this reduced experiment.

Use one CPU core and one library thread, 1 GiB and 270 seconds total, with no new seed. Build the width helper as in the preceding experiments. Run from the root:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 270s prlimit --as=1073741824 python3 -B experiments/joint-fourier-erasure-projected-rows/run.py /tmp/ame-two-lift-widths /tmp/ame-free-fourier-rows.json

Archive the exact certificate and numerical outcomes.
