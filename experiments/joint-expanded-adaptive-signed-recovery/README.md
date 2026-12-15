# Adaptive signed-sector recovery for the expanded split lift

Start at 90e9336315fe40acd3a48d4e26556ab95dfa7434. Preserve the 896 shared moments and the full prior expanded split model. Reproduce the archived buffered signed-sector LP and rational recovery. Record exact failed determinants. First try an exact interval repair on signed-sector diagonal coordinates absent from sampled rows, reflection and both split families, and all signed numerator forms. If that leaves failures, rerun the same LP once with a fixed 1/100000 scaled cushion on the secants of the failed sectors. Verify every original condition from raw networks. Two-site projections are outside this experiment. Numerical failure is inconclusive.

Seed 113006, one core, one thread, 2 GiB and 285 seconds. At most two 45-second LP calls.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 285s prlimit --as=2147483648 python3 -B experiments/joint-expanded-adaptive-signed-recovery/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-adaptive-signed.json /tmp/ame-adaptive-signed.json.gz

Archive exact witness or diagnostics.

## Verified outcome

A rational assignment on 76,487 coordinates preserves all 896 shared values and passes all 3,960 signed-sector determinants, 126,422 shared-center splits, 18,960 ordinary sampled split Grams, 284 reflection signs, 445 closures, and 30,000 sampled equation occurrences. All 76,487 width bounds also pass. [Exact assignment](assignment.json.gz) · [Exact replay counts and diagnostics](result.json)

The first proposal reproduced six failed occurrences of a single four-copy negative sector. The exact interval repair found no eligible adjustment. The second proposal added scaled slack to the two signed secant families for that one diagram quadruple. Its first rational reconstruction passed every original check. The fit reuses the [buffered signed attempt](../joint-expanded-split-signed-sectors/README.md) and Shub Ware's [signed-sector model](../joint-single-site-sectors/README.md).

The indices are the sorted union of the preceding expanded-lift keys and nonconstant signed-sector keys. Missing indices represent zero. The gzip SHA-256 is `42290b3afb2a9690e7c500deb1292ef48823f20850548dd4a0c48e17f73dc8fd`. Append `--verify` to the registered command and substitute the published paths to replay without the optimizer. The combined two-site extension and unrestricted AME(11,3) remain open.
