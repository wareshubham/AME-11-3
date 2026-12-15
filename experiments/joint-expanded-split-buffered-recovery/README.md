# Buffered rational recovery of the expanded split lift

Start at cb7a55fa79323dc695a4d7bdd330209e405b7477. Keep all 896 shared values pinned. Rebuild the same expanded sufficient box and sampled polygon for the 76,444-coordinate model. Add a common scaled buffer to positive box floors and polygon rows with a nonzero fixed offset, and maximize it up to 1/100000. Use one 45-second HiGHS proposal. Recover rational coordinates by enforcing the sampled equations exactly, trying scale-normalized rounding and progressively freezing only coordinate bounds. Replay original sampled equations, widths, reflection and both split families. Signed sectors and two-site projections are outside scope. Numerical failures leave the fixed-section feasibility open.

Seed 113006, one core, one numerical thread, 2 GiB and 285 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 285s prlimit --as=2147483648 python3 -B experiments/joint-expanded-split-buffered-recovery/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-expanded-buffer.json /tmp/ame-expanded-buffer.json.gz

Archive exact replay or all bounded recovery diagnostics.
