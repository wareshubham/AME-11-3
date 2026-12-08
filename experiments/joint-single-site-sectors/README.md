# Joint feasibility of the single-site sectors and shared Fourier boundary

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
