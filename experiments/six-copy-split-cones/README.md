# Joint positivity across vertex splits of the six-copy system

At revision `c96655e`, the reflection and closure witness passes one explicit two-by-two split Gram. Test all the splits from the earlier bbae815 audit together with the 30,000 original rows, all order bounds, all 284 reflection signs and all 445 closure inequalities. Use the first 20 lexicographically sorted nonzero coordinates of the **bb274a6 magnitude-bound witness** at each copy count 3 through 6, so the 80 original diagrams are fixed before testing either later witness. Enumerate unordered nontrivial vertex bipartitions with at most six vertices on each side. Double each half by gluing its free indices to its complex conjugate. If its reduced terminal coordinate is a and its splice exponent is e, the diagonal is a/3^e. A physical pure state requires both diagonals nonnegative and their product at least the square of the original real averaged coordinate. Add a shared variable for any previously unseen terminal diagonal. Do not treat absence as zero in an audited assignment.

Use the frozen seed 113006 and driver from the previous full row test. Verify the published split counts and control values, then evaluate the current witness on every fully specified block. Attempt a rational simultaneous completion, or an exact separating certificate from necessary conditions. For recovery, an inscribed rational polygon in the rotated second-order cone gives sufficient linear constraints. Use exact substitution in the real determinant inequalities for the final test. Failure of an inner approximation is inconclusive. For a missing diagonal that occurs only on the right of determinant inequalities, a positive rational value within its calculated order radius is a valid trial. Recheck any purported contradiction independently from the unrestricted tensor assumptions.

Use one CPU, 1 GiB address space and 240 seconds per pass. Register the driver at experiments/six-copy-split-cones/check.py, report at result.json and independent replay at replay.json. Generate the controls using explicit four-qutrit AME tensors and independently check the doubled network wiring, all determinant signs, the linear equations and the optimized order bounds of a recovered witness. Commands and output scope will accompany the report.

## Recovery with repeated coordinates

At driver revision `36d4121`, the two polygon fits with a positive uniform margin report infeasibility. The coarse outer polygon gives a numerical point that fails exact recovery. Try exact simplification when the center of a block is one of its own diagonals. With nonnegative a and b, the condition a b >= c a² is exactly b >= c a, including at a=0. A constant diagonal also allows one-variable parabolic interpolation using an inner piecewise-linear upper bound on the square. Keep the same diagram list and resource budget. Try scaled rational grids and exact substitution. Record every attempted configuration.

The unbuffered simplified inner LP at grid 8 reports feasibility. Rounding its numerical free variables and restoring the original equalities still violates 116 merged determinant constraints. Try recovering a rational point on the active faces of that same polyhedron. Use rational inward radii, exact values at variable bounds, and rational elimination of near-tight linear inequalities together with the original rows. Accept only exact verification of the original quadratic constraints and order bounds. Use at most three face tolerances per fit under the same limits.

## Exact audit of the previous assignment

All 37,068 previously known diagonal occurrences are nonnegative in the assignment at `c96655e`. Of 18,160 fully specified determinants, 292 are negative. The other 800 splits use at least one previously absent coordinate. For an explicit failure, take the three-copy word with permutation indices (0,0,0,0,1,2,3,3,3,4,4). Number the kets 0–2 and the bras 3–5. Splitting off vertices {0,3} gives a left diagonal of 1/243. The right diagonal is the four-copy terminal (0,0,0,0,1,9,9,9,18,18,23), with no extra scalar factor. The determinant under the archived assignment is exactly

    -17034570385300007203 / 94143178827000000000000000000.

This excludes that assignment from realization by an AME tensor. For the joint fit, the 18,960 splits reduce to 1,040 distinct triples of center and unordered diagonals. Where a triple repeats, the largest splice exponent gives the strongest condition because the center enters squared. The combined system contains 1,370 such inequalities after merging with the reflection closures. All occurrences of each of the 275 additional diagonal coordinates share one value throughout.

## Reproduction

Use Python with NumPy and SciPy, and a C++17 compiler. From the repository root:

    d=experiments/six-copy-split-cones
    c++ -std=c++17 -O2 experiments/six-copy-reflection/mirrors.cpp -o /tmp/ame113-mirrors
    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/orders.cpp -o /tmp/ame113-order-bounds
    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o /tmp/ame113-split-widths
    export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
    taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B "$d/check.py" /tmp/ame113-mirrors /tmp/ame113-order-bounds --faces --witness /tmp/ame113-split-assignment.json.gz
    taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B "$d/verify.py" /tmp/ame113-split-widths

Use an available CPU index if CPU 0 is outside the local affinity mask. Omit `--faces` to reproduce the first three polygon fits. Substitute `--recovery` to reproduce the three simplified fits using the original free-coordinate rounding. The solver-free verifier reads the archived assignment. Its coordinates are stored as sorted pairs of zero-based column index and exact rational value. The first 64,293 columns use the original row-system order, followed by the lexicographically sorted new diagonals. Omitted entries in that ordering denote zero. The constant has value one.

The numerical solver supplies a list of tight constraints. The face-recovery run pins variables at rational bounds, treats selected tight inequalities as equalities, solves the resulting rational linear system, and then substitutes back into the original determinants. The final acceptance test uses the quadratic conditions directly, independently of the polygon approximations.

## Joint feasibility and its scope

A single rational assignment satisfies the selected system. It has 64,556 nonzero entries in 64,568 terminal coordinates. The solver-free replay reconstructs each half with separate labels for original and reflected vertices, tests the raw determinants before deduplication, and checks the earlier equations, reflection signs, closure inequalities and cut-width bounds. For the explicit failure in the previous assignment it also recomputes both reduced diagonals by contracting in reverse vertex order. The files contain the [assignment](assignment.json.gz), [search outcomes](result.json), and [independent replay](replay.json).

An infeasibility proof using only these equations and inequalities would contradict the rational assignment. Realization by one pure eleven-qutrit tensor remains open. One stronger test would keep the same boundary indices on several half-diagrams and require their common Gram matrix to be positive semidefinite. Three-vector determinants couple overlaps that separate two-vector tests do not constrain jointly.
