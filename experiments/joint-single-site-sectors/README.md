# Joint feasibility of the single-site sectors and shared Fourier boundary

**Result.** The single-site swap-sector tests and the shared Fourier matrices admit one common rational assignment. It also satisfies the collective twelve-vector Gram test on every sampled ket-pair cut. The existence of a pure AME(11,3) state remains open. [Final assignment](collective-assignment.json.gz) · [Independent exact replay](replay.json)

Use main at `8f54afc`. Its 64,947-coordinate witness passes the shared four-copy boundary, but fails 126 signed determinants in the separate single-site test. Test all 1,980 site and ket-pair choices in the latter audit with one common assignment. Include both signs even when a reduced coordinate was missing previously. The finite question is whether the earlier six-copy rows, order bounds, split Grams and shared Fourier matrices can hold simultaneously with these 3,960 sector inequalities.

For center and exchanged contractions g,h and doubled contractions d,t, each sign s requires (1+s/3)(d+s t) ≥ (g+s h)². These are necessary for every AME tensor by projection onto the plus and minus eigenspaces of the single-site swap. Keep the 818 Fourier coordinates of the incumbent pinned in a first attempt. Pin g and h to their prior values when available and use zero as a trial for missing numerator coordinates. With these pins the new inequalities are linear in d,t. If necessary release trial coordinates and approximate the squares from above using rational secants, then verify exact determinants. Failure of a pinned or sufficient LP is inconclusive. Introduce each missing coordinate once, with its own tensor-order radius. Reuse the earlier seed 113006 and the frozen set of 20 centers each at three and four copies. Search alone, one CPU/thread, 1 GiB address space and 240 seconds per pass. Seek a fully rational simultaneous assignment or a rational contradiction from necessary conditions with all moments free. Check the control on a small exact AME and independently replay the actual raw sector tests plus all preceding constraints.

Run from the repository root. The required C++ helper builds are in the previous shared-boundary experiment.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B experiments/joint-single-site-sectors/search_joint.py /tmp/ame113-mirrors /tmp/ame113-order-bounds

Archive the search and replay as result.json and replay.json in this directory and any exact assignment alongside them.

## Joint check across all eleven sites of the same cut

The sector fit returned a rational candidate. Its newly assigned one-site exchanges allow a separate exact check on each of the 180 ket-pair cuts without introducing any additional moments. Let A be the two-ket boundary and S_i exchange the two open wires at site i. The vectors S_i A − A/3 are orthogonal to A and mutually orthogonal. For distinct sites the inner product of S_i A with S_j A is the two-site purity 1/9. Each residual vector has squared norm 8/9. Projecting B onto these twelve orthogonal directions gives the unrestricted necessity

    d ≥ g² + (9/8) Σ_i (h_i − g/3)².

Use the same input and limits. Compute exact slack for each cut from the archived joint point, and check it by a separate Gram elimination. If this collective bound fails, try including rational secants or supporting cuts in the joint search. A contradiction for one assignment has scope only on that assignment.

Eight of the first assignment's 120 four-copy cuts violate the twelve-vector check. To search their simultaneous completion, retain the first sector solution as a reference. For each failed cut add a rational tangent to its sum of squares; impose a small buffer of one-sixteenth the observed violation on this search cut. First try fixed numerators, then let the sector numerators move and minimize their total scaled displacement from the reference. Recheck every exact quadratic after each fit; stop at the first common point or after ten repair rounds. Use the same limits per pass. The search cuts alone are insufficient for acceptance.

## Exact outcomes

The archived assignment at `8f54afc` only specified 959 of 1,320 four-copy configurations. Among those, 114 antisymmetric and 12 symmetric determinants were negative. The two new assignments both specify all 1,320, plus all 660 three-copy configurations. The 43 added coordinates are 12 four-copy, 20 five-copy and 11 six-copy terminal moments. All occurrences of each coordinate share one value. The first search found 340 distinct ordered quadruples of reduced diagrams including their splice factors.

| Exact check | First sector assignment | Final assignment |
| --- | ---: | ---: |
| Negative signed determinants among 3,960 | 0 | 0 |
| Four-copy cuts failing the joint twelve-vector Gram, out of 120 | 8 | 0 |
| Three-copy cuts failing the same Gram, out of 60 | 0 | 0 |
| Shared Fourier blocks passing, out of 2,048 | 2,048 | 2,048 |

The 818 terminal values entering the Fourier blocks retain their values from `8f54afc`. Other moments could change. Pinning the exchanged numerators caused failed constant constraints. Releasing those variables produced the first assignment. Seven distinct buffered tangent constraints then sufficed for the final search. The exact check uses the original quadratics. The stronger projection detects an inconsistency that individual symmetric and antisymmetric tests miss, as shown by the first assignment.

The solver-free replay constructs the matchings through explicit original and reflected vertex labels, contracts Schmidt pairs in reverse order, and checks each signed exact Schur complement. For the collective test it independently eliminates the exact Gram of the empty mask and eleven one-site swaps. It verifies all 64,990 optimized order bounds, the 30,000 earlier sampled equations, 18,960 earlier split Grams, 284 reflection signs, 445 closure inequalities, 16 earlier boundary partitions and the 2,048 joint Fourier blocks. This proves feasibility of this finite collection of necessary conditions. Tensor realization and the other contractions of a common pure state remain open.

[First sector assignment](assignment.json.gz) · [Sector search](result.json) · [First collective check](first-projection.json) · [First independent replay](sector-replay.json) · [Final search](collective-result.json)

### Reproduction

Use the C++ helper builds in the [preceding experiment](../four-copy-shared-boundary/README.md#reproduction). From the repository root, choose a CPU available to the local process. The archived runs used CPU 0.

    d=experiments/joint-single-site-sectors
    export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
    run_ame() { taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B "$@"; }
    run_ame "$d/search_joint.py" /tmp/ame113-mirrors /tmp/ame113-order-bounds
    run_ame "$d/projection.py" "$d/assignment.json.gz"
    run_ame "$d/search_joint.py" /tmp/ame113-mirrors /tmp/ame113-order-bounds --collective --output "$d/collective-result.json"
    run_ame "$d/replay.py" /tmp/ame113-split-widths
    run_ame "$d/replay.py" /tmp/ame113-split-widths --collective

The first 64,947 columns follow the published shared-boundary ordering. The last 43 are the lexicographically sorted, previously absent sector terminals. The sparse gzip files omit zeros within this ordering.
