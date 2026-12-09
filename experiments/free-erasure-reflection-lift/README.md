# Common completion with reflection and swap-sector positivity

Input fa24d35b1b60420937a7e115094c203f93b59019. Hold the 105 free-erasure coordinates at their exact values. Let the remaining entries of the shared six-copy assignment vary. Impose the same 30,000 sampled equations, width bounds, 18,960 doubled split tests, 284 reflection signs, 445 reflection closure inequalities and 3,960 signed single-site swap tests as in the archived experiments. Use seed 113006 and the previously recorded centers. No additional random seed. The two-site, shared Fourier and PPT tests are outside this lift.

First try a simultaneous rational completion using the existing sufficient polygon and secant search with only the 105 pins. Use the preceding exact common-equation assignment as the numerical reference. Run at most two 45-second LP trials, switching the displacement objective between the reference numerators and a zero objective if needed. If a restricted LP fails, preserve the outcome as a numerical search result. Test any recovered solution against the original constraints with exact rational replay. Independently rebuild split diagonals, reflection closures and sector matchings using the earlier raw-network verifiers. Record the exact count of any failed sign or determinant. Save a sparse gzip witness only after exact acceptance.

Use one CPU and numerical thread, 1 GiB of address space and a 240-second wall bound. Choose CPU 0 where available. From the root run:

    c++ -std=c++17 -O2 experiments/six-copy-reflection/mirrors.cpp -o /tmp/ame-erasure-lift-mirrors
    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o /tmp/ame-erasure-lift-widths
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B experiments/free-erasure-reflection-lift/run.py /tmp/ame-erasure-lift-mirrors /tmp/ame-erasure-lift-widths /tmp/ame-erasure-reflection.json /tmp/ame-erasure-reflection.json.gz

This is a fixed-section lift. Even a successful certificate will leave other moment constraints and tensor realization open.

## Verified outcome

One rational assignment on 64,656 coordinates preserves all 105 free-erasure moments. The independent replay checked all 30,000 sampled equations, all 64,656 width bounds, 18,960 split Grams, 284 reflection signs, 445 closure inequalities and 3,960 signed single-site swap determinants. The first rational recovery failed two symmetric-sector determinants. The second recovery used a zero objective and passed all of the original constraints exactly. [Search log and replay counts](result.json) · [Exact assignment](assignment.json.gz)

The split and closure tests use Shub Ware's [reflection experiment](../six-copy-split-cones/README.md). The sector fit and separate raw-network replay follow the [joint single-site sector experiment](../joint-single-site-sectors/README.md), with the two-site, shared Fourier and PPT constraints outside the registered scope.

The gzip archive stores a sorted list of index and rational pairs. Its keys are the sorted union of nonconstant sampled equation keys, split and closure diagonals, sector diagram keys and the 105 fixed keys. Missing indices represent zero. The gzip SHA-256 is 050bb54ae5ecb20e4e39824a1abec8c038a6af4c57d4a15540aa14f19b1d1e43. To check the archive without optimization, append --verify to the registered command and replace the two output paths with the published result and assignment paths.
