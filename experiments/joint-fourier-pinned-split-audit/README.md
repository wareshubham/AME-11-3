# Split audit on all 896 shared centers

Start at ac3b9396d2152fa9aea6cc6b3436e3d92734d3be. Apply the archived doubled Gram tests to every split centered at the 896 Fourier, erasure and PPT moments, with each half using at most six copies. Audit two fixed sets using exact rational upper bounds for missing diagonals: all coordinates of the current joint two-site assignment, and its 896 shared coordinates alone. Distinguish fully specified failures from necessary width-envelope failures. Independently replay a short raw doubled-network example for each excluded fixed set and check each width used in the example with the subset dynamic program. No fitting. Sample seed 113006 is used only to reconstruct the archived indexing.

One core, one thread, 1 GiB and 260 seconds. Reuse the archived mirror and width helpers.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 260s prlimit --as=1073741824 python3 -B experiments/joint-fourier-pinned-split-audit/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-fourier-pinned-splits.json

Archive exact findings and any interruption. The unrestricted state problem remains separate from this fixed-section audit.

## Verified outcome

There are 126,422 split occurrences centered on the 896 shared moments. In the full 65,099-moment assignment, 108,508 splits are fully specified and 1,018 of those fail. One additional split fails even when the missing diagonal ranges over its outward width bound. The audit needs 11,448 diagonal keys outside that assignment.

One split already fails when only the 896 shared values are pinned. Let $x_j$ be the moment with key $(4,(0,0,0,0,7,7,7,7,j,j,j))$. Splitting the center $x_{17}$ across vertices $\{0,1,4,5\}$ produces $x_{16}$ on each diagonal, with zero scalar reduction exponents. Thus every qualifying state must have

$$
x_{16} \ge |x_{17}|.
$$

The archived values are $x_{16}=5231581/6561000000000$ and $x_{17}=142823153/88573500000000$. Their determinant is negative. Since both coordinates belong to the shared assignment, varying the other coordinates cannot fix this violation. The previous fit passed its earlier constraints at these same values, so those constraints alone do not imply this inequality. [Counts and independently reduced certificates](result.json)

The split tests reuse Shub Ware's [split cones](../six-copy-split-cones/README.md) and the [pinned-center extension](../joint-ppt-equations-splits/README.md). Raw replay uses the independent vertex-matching implementation. The width certificate also checks the required exponent by subset dynamic programming. This excludes the two specified assignments. Unrestricted AME(11,3) remains open.
