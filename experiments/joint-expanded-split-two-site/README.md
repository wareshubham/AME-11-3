# Joint two-site and expanded split recovery

Start at 4c8eadf683e45e372b327da63a20897138a84192. Keep the 896 shared values pinned and preserve all expanded and ordinary splits, reflection conditions, signed sectors, sampled rows, and widths. Add the 180 two-site projection Grams. Use exact audits of the preceding point, buffered linear supports for failed projections with the archived 1/50 relative diagonal padding, and the established cushion on the previously failing sector. Use at most five 45-second LP calls, anchored on the last rational projection coordinates with scaled L1 distance, and maximize the existing capped buffer with weight 1000000. Recover rational coordinates through the sampled equations. Independently replay all original Gram conditions on raw networks. Numerical failure is inconclusive.

Seed 113006, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-expanded-split-two-site/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-expanded-two.json /tmp/ame-expanded-two.json.gz

Archive bounded diagnostics and any exact witness.

## Verified outcome

A rational assignment on 76,547 coordinates preserves all 896 shared values. It satisfies all 180 two-site projection Grams with strictly positive minimum slack in both copy classes, all 126,422 shared-center splits, and all 3,960 signed-sector determinants. Raw replay also checks 18,960 ordinary split Grams, 284 reflection signs, 445 closures, all 76,547 magnitude bounds, and 30,000 sampled equation occurrences. The Fourier, erasure and PPT checks continue to hold on the same shared coordinates. [Exact assignment](assignment.json.gz) · [Replay and fit diagnostics](result.json)

The preceding assignment had 32 two-site violations visible using only assigned overlaps, including 12 on fully specified Grams. The raw baseline replay verifies a negative Schur complement directly. The five rational recoveries reduced the full two-site failure counts to 22, 9, 7, 1 and 0. The fit reuses the [expanded signed-sector recovery](../joint-expanded-adaptive-signed-recovery/README.md) and Shub Ware's [two-site projection model](../six-copy-spectral-moments/README.md).

The indices are the sorted union of the previous expanded signed lift keys and the nonconstant two-site keys. Missing indices represent zero. The gzip SHA-256 is `aba8ab3ec88320702f19b44c605eec41db9eddabd752ce77db5ef67c3d3c9570`. Append `--verify` to the registered command and substitute the archived report and assignment paths for optimizer-free replay. Realization of the joint moments by one pure eleven-qutrit state with 462 maximally mixed five-site marginals remains open.
