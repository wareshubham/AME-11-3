# Exact shared projection of the original and held-out equations

Start at 0f7b0e4714deb0d71be523ab641b070f6d880d42. Combine the two sets of 30,000 six-copy antisymmetrizer occurrences at seeds 113006 and 113007. Use sparse rational elimination with retained columns last to recover all affine identities supported by the 896 shared moment keys plus normalization. Compare the projected rank to the previous rank-two basis. Verify the ranks modulo 1000003 and replay each new basis row as an exact combination of independently reduced raw networks. Test the archived shared values from 729c631. An excluded point leaves the shared variables free in the unrestricted problem.

One core, one thread, 2 GiB and 285 seconds. No numerical fitting.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 285s prlimit --as=2147483648 python3 -B experiments/joint-heldout-row-projection/run.py /tmp/ame-heldout-projection.json

Archive the ranks and exact sparse certificates.
