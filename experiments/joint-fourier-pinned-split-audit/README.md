# Split audit on all 896 shared centers

Start at ac3b9396d2152fa9aea6cc6b3436e3d92734d3be. Apply the archived doubled Gram tests to every split centered at the 896 Fourier, erasure and PPT moments, with each half using at most six copies. Audit two fixed sets using exact rational upper bounds for missing diagonals: all coordinates of the current joint two-site assignment, and its 896 shared coordinates alone. Distinguish fully specified failures from necessary width-envelope failures. Independently replay a short raw doubled-network example for each excluded fixed set and check each width used in the example with the subset dynamic program. No fitting. Sample seed 113006 is used only to reconstruct the archived indexing.

One core, one thread, 1 GiB and 260 seconds. Reuse the archived mirror and width helpers.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 260s prlimit --as=1073741824 python3 -B experiments/joint-fourier-pinned-split-audit/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-fourier-pinned-splits.json

Archive exact findings and any interruption. The unrestricted state problem remains separate from this fixed-section audit.
