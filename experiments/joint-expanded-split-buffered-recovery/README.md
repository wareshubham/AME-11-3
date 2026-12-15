# Buffered rational recovery of the expanded split lift

Start at cb7a55fa79323dc695a4d7bdd330209e405b7477. Keep all 896 shared values pinned. Rebuild the same expanded sufficient box and sampled polygon for the 76,444-coordinate model. Add a common scaled buffer to positive box floors and polygon rows with a nonzero fixed offset, and maximize it up to 1/100000. Use one 45-second HiGHS proposal. Recover rational coordinates by enforcing the sampled equations exactly, trying scale-normalized rounding and progressively freezing only coordinate bounds. Replay original sampled equations, widths, reflection and both split families. Signed sectors and two-site projections are outside scope. Numerical failures leave the fixed-section feasibility open.

Seed 113006, one core, one numerical thread, 2 GiB and 285 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 285s prlimit --as=2147483648 python3 -B experiments/joint-expanded-split-buffered-recovery/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-expanded-buffer.json /tmp/ame-expanded-buffer.json.gz

Archive exact replay or all bounded recovery diagnostics.

## Verified outcome

A rational assignment on 76,444 coordinates extends all 896 shared Fourier, erasure and PPT values. The first reconstruction passes exact checks of all 126,422 shared-center split occurrences, 18,960 ordinary split Grams, 284 reflection square signs, 445 closures, 76,444 width bounds and 30,000 sampled equation occurrences. The replay independently rebuilds both split families in raw vertex labels. [Exact assignment](assignment.json.gz) · [Recovery diagnostics](result.json)

The scaled buffer reached its registered cap. Recovery fixes nearby coordinate bounds and solves the sampled equations over the rationals. The verifier uses the original determinant inequalities. This reuses Shub Ware's [raw split evaluator](../six-copy-split-cones/README.md) and the [previous expanded box and sampled polygon](../joint-fourier-expanded-split-lift/README.md).

The gzip indices follow the sorted union of the nonconstant sampled-row keys, shared keys and required split and reflection diagonal keys. Missing indices are zero. Its SHA-256 is `dcfa72136422f151f9d238a9fa032dc41efec449dd8d8c4e91ff7b56d9c47ca6`. Append `--verify` to the registered command and substitute the archived paths for optimizer-free replay. Joining the signed-sector and two-site tests to this expanded witness remains open, as does unrestricted AME(11,3).
