# Common completion with the full two-site boundary tests

Start at 950bdbaa5906e173fd127eb0c928deee7dc7aa49 and hold only the 105 free-erasure moments fixed. Retain its equations, radii, reflection, closure and signed single-site tests. Add all 55 two-site projections at each of the 180 sampled cuts. Use the same 30,000 rows, seed 113006, archived cut centers and raw diagrams. First evaluate the previous assignment wherever the required terms are known. For partially specified cuts, evaluate the necessary bound that omits unknown square terms.

Search for a common rational point using the existing sufficient secant solver and exact quadratic supporting cuts for the centered projection. Use the previous reflection lift as a starting point. Continue for up to six LP rounds, each at most 45 seconds, with the same buffer rule as the archived spectral search at buffer 1/200. Prefer small displacement on the projected coordinates. If that sufficient fit fails, try a zero objective within the same round limit. Verify the original determinants and norms by exact rational arithmetic and replay all 180 uncentered projection Grams. Treat a failed numerical fit as a search outcome. Fourier and PPT consistency are outside this experiment.

Use one core and one numerical-library thread, no new seed, 1 GiB of address space and 280 seconds total. From the root, run:

    c++ -std=c++17 -O2 experiments/six-copy-reflection/mirrors.cpp -o /tmp/ame-two-lift-mirrors
    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o /tmp/ame-two-lift-widths
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 280s prlimit --as=1073741824 python3 -B experiments/free-erasure-two-site-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-two-lift.json /tmp/ame-two-lift.json.gz

Archive the audit, attempts and exact certificate in this directory.

## Exact audit and repair outcome

The reflection and single-site witness fails 37 of the 180 necessary two-site bounds. One hundred cuts have every term assigned, and 16 of those cuts fail. The other 21 violations already appear with unassigned squares omitted. In all, 1,648 pair occurrences have unassigned terminal moments. The independent audit regenerated the permutations and used an uncentered Gram Schur complement to confirm the first failure. Its cut is the four-copy word (0,0,0,0,0,7,7,7,7,7,17) with ket pair (0,2), where the exact slack is -719336003726706073637/162679413013056000000000000000000. [Exact audit](result.json)

Five numerically successful LP rounds recovered rational points that passed the earlier tested constraints but still failed 27, 32, 34, 31 and 28 two-site projections, respectively. The sixth numerical fit had no exact active-set recovery at the tried tolerances. No common assignment for the two-site constraints was recovered in the registered budget. The exact exclusions apply to the audited assignments. Feasibility with the 105 pins, and feasibility with the shared moments free, remain open.

The projection proof comes from the [centered boundary bound](../../proofs/two-site-centered-boundary.md). The buffered cuts and independent raw-network calculation follow Shub Ware's [spectral and two-site experiment](../six-copy-spectral-moments/README.md). To replay the archived baseline audit without optimization, add --verify-baseline and use a writable copy of result.json as the report path.
