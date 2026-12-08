# Operator norm bounds on the six-copy contraction search

## Registered direct test

At input revision `62dd24d`, the fixed seed 113006 produces 30,000 six-copy equations with a rational solution. Test whether any solution can also satisfy the operator norm bounds below. A strictly separating, independently replayed rational combination would disprove unrestricted AME(11,3). A rational assignment proves consistency only of the tested necessary conditions.

View a terminal permutation diagram as an 11-regular bipartite multigraph of ket and bra tensors. Process the vertices in any order, keeping a vector on the edges with just one endpoint processed. At a vertex with r edges to earlier vertices, the map from the r incoming indices to the 11−r outgoing indices is a flattening of the state or its complex conjugate, tensored with identity on unaffected edges, up to wire permutations. A normalized AME state gives that map operator norm 3^(-min(r,11−r)/2) by its flat Schmidt spectrum. The initial vector and final scalar have no open wires. Submultiplicativity bounds the absolute diagram value by 3^(-E/2), with E the sum of min(r,11−r) across the order. Optimize E over all orders by dynamic programming on vertex subsets, adjoining one last vertex at a time. This also bounds the absolute real part after averaging site permutations, since the graph and bound are invariant under that average and wire relabeling.

Use one thread, at most 1 GiB address space and 180 seconds per bounded pass. First test the existing exact assignment. If needed, seek a common bounded solution or a separating combination using a sparse linear program with scaled variables. Verify all proposed assignments by rational substitution and by squaring each absolute-value inequality. Check any separating inequality with a rational upper bound on every radius before considering it a candidate. Validate the ordering recurrence against exhaustive small orders and known pure-state contractions; independently recheck any claimed unrestricted contradiction. Commands and paths from the repository root:

    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/orders.cpp -o /tmp/ame113-order-bounds
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 180s prlimit --as=1073741824 python3 -B experiments/six-copy-order-bounds/check.py /tmp/ame113-order-bounds

Save the compact outcome in result.json in this directory. The exact verifier reuses the registered row generator. No random row substitution or larger search is part of this test.
