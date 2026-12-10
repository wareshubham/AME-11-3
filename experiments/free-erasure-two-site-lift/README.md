# Common completion with the full two-site boundary tests

Start at 950bdbaa5906e173fd127eb0c928deee7dc7aa49 and hold only the 105 free-erasure moments fixed. Retain its equations, radii, reflection, closure and signed single-site tests. Add all 55 two-site projections at each of the 180 sampled cuts. Use the same 30,000 rows, seed 113006, archived cut centers and raw diagrams. First evaluate the previous assignment wherever the required terms are known. For partially specified cuts, evaluate the necessary bound that omits unknown square terms.

Search for a common rational point using the existing sufficient secant solver and exact quadratic supporting cuts for the centered projection. Use the previous reflection lift as a starting point. Continue for up to six LP rounds, each at most 45 seconds, with the same buffer rule as the archived spectral search at buffer 1/200. Prefer small displacement on the projected coordinates. If that sufficient fit fails, try a zero objective within the same round limit. Verify the original determinants and norms by exact rational arithmetic and replay all 180 uncentered projection Grams. Treat a failed numerical fit as a search outcome. Fourier and PPT consistency are outside this experiment.

Use one core and one numerical-library thread, no new seed, 1 GiB of address space and 280 seconds total. From the root, run:

    c++ -std=c++17 -O2 experiments/six-copy-reflection/mirrors.cpp -o /tmp/ame-two-lift-mirrors
    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o /tmp/ame-two-lift-widths
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 280s prlimit --as=1073741824 python3 -B experiments/free-erasure-two-site-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-two-lift.json /tmp/ame-two-lift.json.gz

Archive the audit, attempts and exact certificate in this directory.
