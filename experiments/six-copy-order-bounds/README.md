# Operator norm bounds on the six-copy contraction search

## Registered direct test

At input revision `62dd24d`, the fixed seed 113006 produces 30,000 six-copy equations with a rational solution. Test whether any solution can also satisfy the operator norm bounds below. A strictly separating, independently replayed rational combination would disprove unrestricted AME(11,3). A rational assignment proves consistency only of the tested necessary conditions.

View a terminal permutation diagram as an 11-regular bipartite multigraph of ket and bra tensors. Process the vertices in any order, keeping a vector on the edges with just one endpoint processed. At a vertex with r edges to earlier vertices, the map from the r incoming indices to the 11−r outgoing indices is a flattening of the state or its complex conjugate, tensored with identity on unaffected edges, up to wire permutations. A normalized AME state gives that map operator norm 3^(-min(r,11−r)/2) by its flat Schmidt spectrum. The initial vector and final scalar have no open wires. Submultiplicativity bounds the absolute diagram value by 3^(-E/2), with E the sum of min(r,11−r) across the order. Optimize E over all orders by dynamic programming on vertex subsets, adjoining one last vertex at a time. This also bounds the absolute real part after averaging site permutations, since the graph and bound are invariant under that average and wire relabeling.

Use one thread, at most 1 GiB address space and 180 seconds per bounded pass. First test the existing exact assignment. If needed, seek a common bounded solution or a separating combination using a sparse linear program with scaled variables. Verify all proposed assignments by rational substitution and by squaring each absolute-value inequality. Check any separating inequality with a rational upper bound on every radius before considering it a candidate. Validate the ordering recurrence against exhaustive small orders and known pure-state contractions; independently recheck any claimed unrestricted contradiction. Commands and paths from the repository root:

    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/orders.cpp -o /tmp/ame113-order-bounds
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 180s prlimit --as=1073741824 python3 -B experiments/six-copy-order-bounds/check.py /tmp/ame113-order-bounds

Save the compact outcome in result.json in this directory. The exact verifier reuses the registered row generator. No random row substitution or larger search is part of this test.

## Independent witness replay

Register a solver-free replay of any recovered assignment, storing its nonzero coordinates in keys' lexicographic order (zero-based column indices). Check every raw row by substitution and every radius with rational arithmetic. Recompute each order optimum by tracking the number of edges crossing the set of processed vertices. If the open-edge count changes from b to c at an insertion, then |c−b| = |11−2r|. For 2k vertices the optimal exponent is 11k minus one half of the least total absolute change of the open-edge count along a complete ordering. Use a separate subset recurrence and independently enumerate the permutation images. Use the same per-pass resource limits as above.

## Result

The substitution witness from the preceding experiment violates 671 of the diagram bounds. For example, take the four-copy diagram with site permutations numbered

    0, 0, 0, 0, 1, 7, 8, 22, 22, 22, 22

in zero-based lexicographic order on the image tuples. Number the kets 0 through 3 and the bras 4 through 7. The vertex order (6,1,5,3,7,2,4,0) gives incoming degrees (0,5,5,6,5,6,6,11). Its exponent is 30. This is optimal since only the six interior vertices can contribute and each contributes at most five. The former assignment gives −277607/23245229340, exceeding the allowed magnitude 1/14348907 by a factor of 277607/1620. This rules out that assignment as data from an AME state.

The replacement rational assignment satisfies all 30,000 original rows and the optimized bounds on all 64,293 terminal coordinates. Over all coordinates the largest squared ratio of magnitude to bound is exactly 1583714020849/56250000000000, so every coordinate uses less than 16.8% of its allowed magnitude. One common coordinate is used each time the same reduced diagram appears. The bounds and equations together therefore admit a rational solution. Realizability of all these coordinates by powers of a single pure state remains open.

The compressed certificate lists the nonzero rational values by sorted column index. Omitted columns have value zero and the constant coordinate is one. The solver-free verifier regenerates the equations, substitutes all coordinates, and computes the exponents from the site permutations using cut-width variation. [Exact assignment](assignment.json.gz) · [Search result](result.json) · [Replay](replay.json)

    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o /tmp/ame113-width-bounds
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 180s prlimit --as=1073741824 python3 -B experiments/six-copy-order-bounds/verify.py /tmp/ame113-width-bounds

Pass the optional argument `--witness PATH` to check.py to save a fresh optimizer-assisted assignment. The saved rational witness can be checked independently of the optimizer version.
