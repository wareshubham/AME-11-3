# Exact shared projection of the original and held-out equations

Start at 0f7b0e4714deb0d71be523ab641b070f6d880d42. Combine the two sets of 30,000 six-copy antisymmetrizer occurrences at seeds 113006 and 113007. Use sparse rational elimination with retained columns last to recover all affine identities supported by the 896 shared moment keys plus normalization. Compare the projected rank to the previous rank-two basis. Verify the ranks modulo 1000003 and replay each new basis row as an exact combination of independently reduced raw networks. Test the archived shared values from 729c631. An excluded point leaves the shared variables free in the unrestricted problem.

One core, one thread, 2 GiB and 285 seconds. No numerical fitting.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 285s prlimit --as=2147483648 python3 -B experiments/joint-heldout-row-projection/run.py /tmp/ame-heldout-projection.json

Archive the ranks and exact sparse certificates.

## Verified outcome

The combined sample has 12,507 nonzero row occurrences and exact row rank 9,144. Its projection onto the 131,318 omitted columns has rank 9,142. Both ranks replay modulo 1,000,003. The difference is two, so the complete set of affine relations supported on the shared coordinates has dimension two. Both previous basis relations lie in this space, and the two exact combinations replay from three raw networks. The held-out sample gives no additional shared affine identity. [Exact basis, source networks and ranks](result.json)

The shared assignment at 729c631 satisfies both basis relations. Hence it admits an algebraic extension solving all 60,000 equation occurrences jointly. To see this, write the combined system as $A u+B s=0$ for omitted moments $u$ and shared moments $s$, including the constant. The basis conditions say $B s$ is orthogonal to every vector in the left kernel of $A$. Therefore $-B s$ lies in the column space of $A$ over the rationals. Magnitude bounds and positivity still constrain the possible algebraic extensions.

The calculation reuses Shub Ware's [six-copy sampler](../six-copy-contractions-2026-12-08/README.md) and the [previous exact row-projection method](../joint-fourier-exact-row-projection/README.md). Replaying the registered command regenerates the basis and independently reduces its source networks.
