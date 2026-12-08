# Three-copy moment positivity across the four-copy boundary

Start at `6dd00d3`. A hypothetical AME(11,3) supplies both the factorized three-copy PPT operator and the four-copy shared-boundary moment blocks. Their 24 independent real three-copy contractions must agree. The earlier 303-block PPT witness and the Fourier boundary witnesses were obtained in separate coordinates. Test the joint necessary conditions on their common variables.

Construct an exact affine change of coordinates from the 24 irreducible permutation contractions to the 151 signed-orbit weights of the factorized PPT model. Evaluate the local symmetric, alternating and standard matrix units in the site permutation algebra, then reduce each product contraction using the frozen Schmidt rules. Check the inverse through local permutation traces and verify the original affine factorization equations. Use the pinned three-copy entries of the latest joint single-site witness and the archived factorized PPT witness as cross-checks. Test every original and partially transposed PSD block by rational arithmetic. Search the shared four-copy boundary with the PPT witness's exact third moments, and, if necessary, couple the free three-copy block positivity conditions to the boundary search. A contradiction must hold with unrestricted three-copy coordinates and be independently replayed with exact PSD dual weights. A feasible moment point supplies no pure-state construction.

One process and numerical-library thread, 1 GiB of address space, 240 seconds per pass. The transforms are exhaustive without random sampling. The previous witness used seed 113006 for its six-copy column order. Use check.py, the search report result.json, and an independent replay in this directory. From the repository root:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B experiments/three-copy-positivity-bridge/check.py

Use the existing small width/order helpers and Clarabel 0.11.1 for numerical proposals. Accept final signs, assignments or separating weights only in exact arithmetic.
