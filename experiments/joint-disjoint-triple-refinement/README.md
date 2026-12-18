# Refinement of the four remaining coupled triple tests

Start at f9a266f8d1d33247457b79a6064ffdcd9ce0afc5 and use its 176-of-180 rational candidate as the first anchor. Preserve all 896 shared values and the same 144,214-coordinate model. Seed known split cushions from the previous runs. Add supports for failed or unresolved coupled tests with padding 1/4 of the diagonal. Guard certified passing cuts whose slack lies below 1/128 of their diagonal using supports padded by at most half their slack. Reuse the buffered LP and rational recovery. Preserve the best candidate passing the earlier checks and independently replay all coupled cuts from the raw networks.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds. At most six 45-second LP calls within the wall budget. Numerical failure is inconclusive.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-disjoint-triple-refinement/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-disjoint-refinement.json /tmp/ame-disjoint-refinement.json.gz

Archive exact recovery and replay or bounded diagnostics.
