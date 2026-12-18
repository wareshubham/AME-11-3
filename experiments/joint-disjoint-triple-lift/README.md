# Joint lift through the coupled triple Gram tests

Start at a851f350f96ffa12ead2f21c722a8ad3db2fd637. Keep the 896 shared values fixed in the 144,214-moment model and use the latest verified point as the anchor. Include the coupled Gram for every one of the 180 cuts using all available triples. For a failing cut, use a rational quadratic trial vector to generate its linear support and cushion it by 1/8 of the diagonal. Retain the earlier split cushions and signed-sector buffer. Allow up to six 45-second LP calls within the wall budget. Recover rational moments and independently rebuild the raw triple overlaps for exact certification. Preserve the best replayed candidate. A numerical failure is inconclusive.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-disjoint-triple-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-disjoint-triple-lift.json /tmp/ame-disjoint-triple-lift.json.gz

Archive exact results and bounded diagnostics.
