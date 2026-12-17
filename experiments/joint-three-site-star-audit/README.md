# Three-site swap projection audit

Start at 6887357599ee1b20c8cf87a9ad2f47182dbefbdd. For each of the 180 archived swap cuts, extend the degree-two projection by known triple overlaps containing a fixed site. Audit all eleven choices against the exact archived point. The largest symmetric difference is five. Independently reconstruct a failing raw contraction and replay its uncentered Gram if present. A violation excludes only the fixed assignment.

Seeds 113006 and 113007. One core, one thread, 2 GiB and 290 seconds. No fitting.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=2147483648 python3 -B experiments/joint-three-site-star-audit/run.py /tmp/ame-two-lift-mirrors /tmp/ame-three-site-star.json

Archive exact counts and certificates.
