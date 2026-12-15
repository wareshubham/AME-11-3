# Adaptive signed-sector recovery for the expanded split lift

Start at 90e9336315fe40acd3a48d4e26556ab95dfa7434. Preserve the 896 shared moments and the full prior expanded split model. Reproduce the archived buffered signed-sector LP and rational recovery. Record exact failed determinants. First try an exact interval repair on signed-sector diagonal coordinates absent from sampled rows, reflection and both split families, and all signed numerator forms. If that leaves failures, rerun the same LP once with a fixed 1/100000 scaled cushion on the secants of the failed sectors. Verify every original condition from raw networks. Two-site projections are outside this experiment. Numerical failure is inconclusive.

Seed 113006, one core, one thread, 2 GiB and 285 seconds. At most two 45-second LP calls.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 285s prlimit --as=2147483648 python3 -B experiments/joint-expanded-adaptive-signed-recovery/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-adaptive-signed.json /tmp/ame-adaptive-signed.json.gz

Archive exact witness or diagnostics.
