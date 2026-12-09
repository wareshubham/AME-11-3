# Exact projection of the six-copy equations onto the erasure witness

Pin the 105 coordinates of the rational free-erasure witness at input revision 0b3617e8701ae2872eee6bd78bffefc25922665b. Let every other coordinate vary. Regenerate all 30,000 antisymmetrizer relations with seed 113006 and the unchanged reducer. For each row meeting the pinned coordinates, compute the exact pinned sum and an outward bound on the unknown sum using the cut-width norm bound. Check whether zero remains possible. Compare with the previous nested matrix witness on the same keyed column set. If a row leaves no possible extension, preserve its raw permutations, exact coefficients, pinned contribution and width allowance. Independently rebuild its alternating sum and audit the width calculation by enumerating vertex orderings through subset dynamic programming in Python. Include a direct five-copy consistency control when a row reduces entirely to assigned coordinates.

Use one process and numerical thread, at most 180 seconds and 1 GiB. A negative result excludes the fixed 105-coordinate witness from a full contraction lift. Any row that passes can still be incompatible with other rows. Free joint feasibility remains open unless an argument eliminates all possible moments.

From the root run:

    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o /tmp/ame-erasure-lift-widths
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 180s prlimit --as=1073741824 python3 -B experiments/free-erasure-lift-audit/check.py /tmp/ame-erasure-lift-widths /tmp/ame-erasure-lift-audit.json

Archive exact results and any separation certificate in this directory.

## Exact outcome

Of 30,000 regenerations, 5,940 gave nonempty equations and 1,481 involved a pinned term. The affected rows collectively involved 6,572 unpinned coordinates and none was fully pinned. Every affected row meets the outward bound for both the free-erasure witness and Shub Ware's earlier nested matrix witness. [Earlier nested assignment](../nested-partial-transpose/README.md)

In addition, each affected row has a rational completion within the true magnitude bounds when considered individually. To check this, use 577350269/10^9 as a rational lower bound on 1/sqrt(3) in the odd-exponent radius. The required total residual is at most the sum of the inner radii times the absolute coefficients. A common signed fraction of those inner radii then cancels the pinned residual exactly. The script independently rebuilt the tightest row for both assignments, row 327, with explicit alternating wire permutations, checked the needed exponents by a separate vertex-order recurrence and verified the resulting completions. The radius computation uses Shub Ware's [contraction-order bound](../six-copy-order-bounds/README.md).

Individual completions may assign different values to the same terminal moment. A simultaneous completion of all equations and Gram constraints remains open. [Exact audit](result.json)
