# Shared partial-transpose spectra through six copies

Integer eigenvalue multiplicities give stricter bounds on the third and fifth moments at 15 of the 18 lower or upper endpoints across the nine cut types. One common rational moment assignment passes all 324 spectral principal minors, all 180 complete two-site boundary tests and the preceding three- through six-copy checks. Unrestricted AME(11,3) remains open. [Proof](../../proofs/six-copy-spectral-multiplicities.md) · [Verified assignment](assignment.json.gz) · [Independent replay](replay.json)

At `4cb3c2f`, test the contraction assignment from `efc2816` by requiring third through sixth moments of each partial transpose to come from a single Hermitian operator with the AME spectral bound. Earlier balanced-cut work treated moments through degree four. The subsequent two-site swap calculation used a different Gram matrix. Use all tripartitions with each block containing at most five sites, identify all shared permutation terminals, and check all distinct choices of the transposed pair. Extend the known moment constraints with the exact degree-six Hankel and interval localizing matrices. Look for a contradiction with unpinned moments or a joint rational spectral extension. Compare fully determined principal minors before filling any missing coordinates. The input assignment supplies trial values only. A contradiction in that section excludes only those values.

Use one CPU, one numerical thread, 1 GiB of address space and at most 240 seconds per pass, with seed 113006 solely for regenerating old coordinate indices. No sampling of bipartitions within a shape is needed after site averaging. Test the permutation prescription directly on a small exact state. Recheck a rational spectral witness by exact principal minors or a rational nonnegative measure. Seek compatibility with the previously checked contraction equations and use exact checks for conclusions. Record results in this directory. From the repository root run spectral.py followed by the independent verifier documented below.

For the joint test, keep the 818 previously verified Fourier entries and all nine pairs' moments through degree four fixed. Derive each allowed fifth-moment interval from the two degree-five localizing matrices. Derive the sixth-moment lower and upper parabolas from the degree-six Hankel and interval matrices. Use 16 rational secant intervals per parabola as sufficient search restrictions, then check the original matrices exactly. Add every missing fifth- and sixth-moment coordinate, and every missing two-site exchange at the 180 cuts from 4cb3c2f. Use the previous sector LP with up to eight rounds of rational supporting cuts for the 67-vector Gram. Pin existing Fourier coordinates only as specified above. A failed inner approximation gives no unrestricted obstruction. Archive recoveries and failed searches.

Use the finite spectral dimension as an additional analytic test. With the trace and purity fixed, interpolate x^3 and x^5 at the extremal two-point law supported on −1 and a double node u. Bound how closely any D eigenvalues can approach this law when its mass at −1 times D is nonintegral. Apply the reflected argument for upper bounds, verify every rational endpoint, and evaluate the old and repaired moments. This check uses the same nine cut types and the same budget.

The first eight-round simultaneous fit repaired all spectral matrices. Six two-site projections still failed in the last proposal. Retain first-fit.json. For a second pass, buffer each violated tangent by the larger of one-sixteenth of its observed deficit and one two-hundredth of its current diagonal. Include the finite-dimension fifth-moment bounds in the LP. Use the same eight-round and resource limits. Evaluate all original constraints after recovery.

## Results

Seven of the nine retained-pair size choices have an exactly negative principal minor at the old assignment. Four of the failures can already be seen from a nonnegative fifth-degree polynomial taking a negative assigned expectation on a diagonal of a localizing matrix. For example on the 2,4,5 cut, the normalized fifth moment equals −1/27, and the expectation of x⁴(1+x) is strictly negative. The proof gives a bound on the fifth moment using only the trace, purity and integer spectral dimension. These apply to every labeled cut of that size. [Exact values](audit.json) · [Dimension-dependent bounds](../../proofs/six-copy-spectral-multiplicities.md)

The isolated rational grid search kept all 13 previously known third- and fourth-order coordinates from these spectral tests. It found nine supported probability measures, with 46 nonzero masses in total, that share the 31 required terminal values. These measures concern scalar moments only. [Grid witnesses](spectra.json)

The second joint fit reached a rational assignment in six rounds. Its first 64,990 coordinates use the previous ordering and its last 74 are the sorted additional spectral or two-site terminals. Omitted entries in this ordering are zero. The assignment covers all 55 pairs on each of the 180 boundary cuts, including the 1,413 formerly unavailable occurrences. It retains the three-copy PPT witness and the 818 Fourier entries. The exact checks use all 324 spectral principal minors, both integer bounds at each of degrees three and five, and the original Gram tests. A physical tensor realizing the moment data remains unknown. [Joint assignment](assignment.json.gz) · [Recovery](joint.json) · [Independent replay](replay.json)

For the two-site test the replay directly inverts the common uncentered 67-by-67 Gram matrix with entries 3^(−|U△V|) over all subsets U,V of size at most two. It evaluates its Schur complement at each of the 180 cuts. It reconstructs the exchanged networks in raw permutation coordinates. For the spectral control it computes the partial transpose of a three-qutrit pure state with five nonzero signed amplitudes, then independently sums the copy-permutation contractions for all three bipartite reductions through degree six. Results agree on all 18 traces.

## Reproduction

Use Python 3.12 or later with NumPy, SciPy and SymPy. Build the following helpers, choosing one CPU available to the process. The verifier requires no optimization solver.

```sh
c++ -std=c++17 -O2 experiments/six-copy-reflection/mirrors.cpp -o /tmp/ame113-mirrors
c++ -std=c++17 -O2 experiments/six-copy-order-bounds/orders.cpp -o /tmp/ame113-order-bounds
c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o /tmp/ame113-split-widths
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
run_ame() { taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B "$@"; }
d=experiments/six-copy-spectral-moments
run_ame "$d/spectral.py"
run_ame "$d/measures.py" /tmp/ame113-split-widths
run_ame "$d/joint.py" /tmp/ame113-mirrors /tmp/ame113-order-bounds /tmp/ame113-split-widths --baseline
run_ame "$d/joint.py" /tmp/ame113-mirrors /tmp/ame113-order-bounds /tmp/ame113-split-widths
run_ame "$d/verify.py" /tmp/ame113-split-widths --joint "$d/assignment.json.gz"
```

The first implementation of the joint search stopped during setup because a local module shadowed the earlier order-bound helper. The spectral audit module was renamed before either simultaneous fit ran.
