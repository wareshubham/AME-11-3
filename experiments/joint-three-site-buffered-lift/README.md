# Cushioned recovery of the three-site projection lift

Start at e228368db873a03dbf9d16d4ffdc165b95696b13. Keep all 896 shared values fixed and enforce the same 144,214-coordinate model and 1,980 three-site projections. Seed the polygon with the cushioned supports from the split determinants that failed in the last three-site search and the preceding held-out positivity run. Use relative padding 1/8 on failed three-site projections and keep the scaled L1 anchor on the last exact iterate. Allow up to six 45-second LP calls within the wall budget. Preserve the best exactly recovered candidate and independently replay all earlier tests and the known triple projections before claiming a joint witness. Numerical failure is inconclusive.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-three-site-buffered-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-three-site-buffered.json /tmp/ame-three-site-buffered.json.gz

Archive exact replay or bounded diagnostics.
