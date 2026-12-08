# Compatibility of nested partial-transpose spectra

## What holds for an unrestricted state

For every choice of the discarded qutrit and every five-versus-five split of the other ten, put \(X=243\rho_{AB}^{T_B}\). Tracing any single site out of \(X^2\) gives the identity on the remaining nine. This follows from the Schmidt isometry of the original pure state on the complement of six sites. The theorem also gives a conditional second moment of exactly 1/3 on each extension of a child with a five-site side, and five cubic–quartic inequalities. The proof applies to each labeled tensor before any site average. [Derivation](../../proofs/nested-partial-transpose-spectra.md)

The converse holds. For each target five-site set B, choose one omitted site and one erased site outside B, distinct from each other. If the corresponding traced square is the identity on one common normalized pure tensor, its trace forces the omitted qutrit to have purity 1/3. Tracing over the other four sites then forces the target marginal to equal I/243. Repeating this for all 462 target sets certifies AME. A direct expression for each test uses just two ordinary marginals contracted through the omitted site. Its index formula passed all 24 complex-amplitude controls, and the erasure identity passed all 60 positive controls. Two Bell pairs and a pure erased site show explicitly why one such test only certifies its target side and the omitted site. [Proof and contraction formula](../../proofs/nested-partial-transpose-spectra.md#a-converse-on-a-single-pure-tensor) · [Control results](converse-control.json)

## Exact results

The preceding 65,064-coordinate assignment specifies 70 of the 105 nonconstant terminal values needed for the new tests. Of 288 positive-semidefinite matrix tests, 164 matrices were fully specified. In 83 matrices a fully specified principal minor was strictly negative. For example, extend the four-site side of a (3,4,4) cut. The assigned expectation of the nonnegative function \((1-y)x^2y^2\) was −32336431999999/2700000000000000. This rules out that particular assignment as the moments of an AME tensor. [Audit](audit.json)

A different exact rational assignment satisfies all 288 matrices, all five cubic–quartic inequalities, and the earlier contraction, positivity and dimension checks together. It retains the 27 prescribed Fourier and low-degree spectral coordinates in the nested system. The first 65,064 coordinates follow the preceding order with refitted values. The 35 new coordinates follow in sorted terminal order. The replay checks 54 direct mixed traces on a four-qutrit control and 60 one-site erasures on the five-qubit cycle AME control. It rebuilds the networks in reversed copy order, checks exact characteristic polynomials, and replays the previous checks on the same vector. [Joint assignment](assignment.json.gz) · [Recovery](joint.json) · [Replay](replay.json)

A separate search required actual positive probability laws on a fixed rational grid. Each cut type uses one shared marginal in every occurrence. The strongest exact result uses 14 marginals and 18 pairwise joint laws on the denominator-24 grid. The 1,991 positive cells satisfy all 504 mixed-moment identities through total degree six, the conditional mean and sibling second-moment identities at each child atom, and the value 1/3 wherever the flat conditional square is required. It retains the same 27 prescribed coordinates. The independent replay evaluates the rational sums from the cell weights, checks the three-point spectrum at every six-site-side parent, and tests the dimension bounds of main commit `93baff0`. [Rational laws](coupling-flat-24.json.gz) · [Exact checks](law-replay.json)

The two witnesses have different higher moments. Fixing the grid witness in the full contraction fit gave numerical infeasibility in its buffered secant model. Conversely the denominator-24 grid solver reported infeasibility when all 70 shared coordinates were fixed to the newly verified matrix witness. Both trials restrict the feasible set. Whether a single law satisfies both sets of constraints when their shared coordinates are allowed to vary remains open. Even such a law would still require a tensor realization. No eleven-qutrit state or unrestricted nonexistence certificate was obtained. [Fixed-law fit](law-lift/joint.json) · [Fixed-prefix grid trial](coupling-flat-24-prefix.json)

The earlier denominator-12 law with six prescribed third-degree coordinates satisfies the sibling equality but fails the flat conditional square in 50 atom/arm checks. Enforcing flatness on that grid produced a second exact law with six prescribed coordinates and 1,109 positive cells. The attempt with 27 prescribed coordinates reported numerical infeasibility on that grid. [First grid log](coupling-12.json) · [Flat-square grid log](coupling-flat-12.json) · [Denominator-24 log](coupling-flat-24.json)

## Reproduction

Use Python, NumPy, SciPy and SymPy. The SDP search also uses Clarabel. From the repository root, build the three C++ helpers as in the [previous experiment](../six-copy-spectral-moments/README.md#reproduction). Set the CPU number to one available on the machine.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
run_ame() { taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B "$@"; }
d=experiments/nested-partial-transpose
old=experiments/six-copy-spectral-moments
w=/tmp/ame113-split-widths

# Independent verification of the two published witness types.
run_ame "$d/nested_replay.py" "$w"
run_ame "$d/law_verify.py" "$w" "$d/coupling-12.json.gz" --sibling-only
for f in coupling-flat-12 coupling-flat-24; do
  run_ame "$d/law_verify.py" "$w" "$d/$f.json.gz"
done

# Regenerate the audit and joint matrix witness.
run_ame "$d/nested.py"
run_ame "$d/solve.py" "$w"
run_ame "$old/joint.py" /tmp/ame113-mirrors /tmp/ame113-order-bounds "$w" --extra-pins "$d/fit.json" --outdir "$d"

# Regenerate the probability laws and the two restricted lift attempts.
run_ame "$d/coupling.py" "$w" --den 12
run_ame "$d/coupling.py" "$w" --den 12 --flat
run_ame "$d/coupling.py" "$w" --den 24 --flat --fourth-only
run_ame "$d/coupling.py" "$w" --den 24 --flat --shared-prefix
run_ame "$old/joint.py" /tmp/ame113-mirrors /tmp/ame113-order-bounds "$w" --extra-pins "$d/coupling-flat-24.json.gz" --outdir "$d/law-lift"
```

## Registered experiment

Start at main `0b98c4c`. Its 65,064 moments pass the six-copy scalar spectral and two-site tests. Test whether the spectrum of a partial transpose and that of a one-site extension can come from the same tensor. Use all nine child types from the six-copy spectral experiment and add one of the complementary sites to either side. Include extensions with a six-site side. The normalized partial trace gives a spectral coupling with a prescribed conditional mean. The two possible choices of transpose on the new site also have the same conditional second moment up to the known rescaling. The earlier scalar spectral checks treated the cuts separately.

Expand mixed spectral moments of total degree through six as closed permutation networks. Check positive moment and support matrices, the martingale identities, and the common conditional variance. Audit every fully specified principal submatrix of the incumbent, keeping absent terminals unknown. Try the unrestricted affine conditions with all nonconstant variables free for an exact separating certificate or a common feasible assignment. Use the previous rational points as trial pins, releasing trial pins for any universal conclusion. Recheck outputs with independent wiring or an explicit finite-dimensional control. Record the scope and exact signs here.

One thread, 1 GiB address space and at most 240 seconds per pass. No random sampling. The old column order uses seed 113006. Use the resource wrapper in Reproduction for the audit, fit and independent replay. Keep the incumbent unchanged. A failed numerical solve or a contradiction at one pinned vector cannot settle AME(11,3).

Try a simultaneous lift using the validated nested assignment as trial pins in the earlier 65,064-coordinate solver. Continue to enforce the old two-site and scalar spectral checks, and append new nested terminals in sorted order. Use the same eight-round limit and time/memory limits per pass. If exact trial pins prevent a lift, try projecting necessary six-copy conditions into the nested SDP or releasing pins. A numerical restriction or a separating inequality for trial pins alone has no unrestricted implication.

An exact common solution of the finite matrices also permits a stronger test. Seek one nonnegative rational probability law for each cut spectrum and a joint law per one-site extension, sharing the marginals across all edges. Impose the conditional mean and the conditional second-moment agreement at every child atom. For a six-site parent side use its exact three-point spectrum. On a cut with a five-site side test the implied identity for the squared partial transpose under erasure of a site on the opposite side. Use symmetric rational grids of denominator 12 or 24, with a 60-second solver limit, followed by bounded exact basis recovery. If the strongest pins fail on the grid, release the trial pins before drawing conclusions. Numerical infeasibility on a grid is inconclusive. Preserve a rational solution of the finite matrices separately.

The finite-dimensional square identity fixes the conditional second moment pointwise when the child has a five-site side. Impose this stronger condition at every atom on the denominator-12 grid. The initial coupled law enforced equality between the two arms at every atom. Preserve that initial result. Retry the fourth-order and Fourier pins with the flat-square condition using HiGHS interior point and the same 60-second solver limit before releasing pins.

## Registered converse and tensor check

Test whether the balanced erasure equations are also sufficient when evaluated on one actual normalized pure tensor. Derive the traced square by contracting the two ordinary reductions through the omitted qutrit, and compare both sides on complex integer four-qutrit amplitudes for all 24 assignments of the four roles. Check a zero-residual control on all 60 five-qubit cycle cases and a single-site product-state failure. Use deterministic exact integer arithmetic with a 20-second wall cap and 256 MiB address-space cap. Run `OPENBLAS_NUM_THREADS=1 taskset -c 0 timeout 20s prlimit --as=268435456 python3 -B experiments/nested-partial-transpose/converse_control.py`. Record the theorem and counts in the proof and the experiment directory.
