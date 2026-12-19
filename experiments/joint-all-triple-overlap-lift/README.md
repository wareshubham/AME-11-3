# Joint lift through all triple overlaps

Start at a14be8915206b19ae5fe699c6d96925fb07a3201. Introduce every missing triple overlap needed by the 180 coupled Gram tests. Audit the zero-filled incumbent, then hold only the 896 shared values fixed during any fit. Retain both equation samples and all prior positivity tests. Reuse the buffered fit, including its split cushions, signed-sector support and guarded coupled projection cuts. Allow up to six 45-second calls inside the wall limit. Independently rebuild every triple overlap and replay the exact coupled inequalities, bounds and prior tests. Numerical failure is inconclusive.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-all-triple-overlap-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-all-triple-lift.json /tmp/ame-all-triple-lift.json.gz

Archive exact outcome and bounded diagnostics.
