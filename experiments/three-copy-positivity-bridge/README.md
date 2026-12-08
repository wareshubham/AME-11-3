# Three-copy moment positivity across the four-copy boundary

The candidate at `6dd00d3` assigns a negative probability to a product of local three-copy projectors. A replacement rational assignment satisfies the 303 three-copy positivity blocks, the 2,048 four-copy Fourier blocks and the sampled six-copy tests simultaneously. The existence of an unrestricted AME(11,3) state remains open. [Exact projector check](replay.json) · [Simultaneous assignment](collective-assignment.json.gz) · [Independent verification](joint-replay.json)

Start at `6dd00d3`. A hypothetical AME(11,3) supplies both the factorized three-copy PPT operator and the four-copy shared-boundary moment blocks. Their 24 independent real three-copy contractions must agree. The earlier 303-block PPT witness and the Fourier boundary witnesses were obtained in separate coordinates. Test the joint necessary conditions on their common variables.

Construct an exact affine change of coordinates from the 24 irreducible permutation contractions to the 151 signed-orbit weights of the factorized PPT model. Evaluate the local symmetric, alternating and standard matrix units in the site permutation algebra, then reduce each product contraction using the frozen Schmidt rules. Check the inverse through local permutation traces and verify the original affine factorization equations. Use the pinned three-copy entries of the latest joint single-site witness and the archived factorized PPT witness as cross-checks. Test every original and partially transposed PSD block by rational arithmetic. Search the shared four-copy boundary with the PPT witness's exact third moments, and, if necessary, couple the free three-copy block positivity conditions to the boundary search. A contradiction must hold with unrestricted three-copy coordinates and be independently replayed with exact PSD dual weights. A feasible moment point supplies no pure-state construction.

One process and numerical-library thread, 1 GiB of address space, 240 seconds per pass. The transforms are exhaustive without random sampling. The previous witness used seed 113006 for its six-copy column order. Use check.py, the search report result.json, and an independent replay in this directory. From the repository root:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B experiments/three-copy-positivity-bridge/check.py

Use the existing small width/order helpers and Clarabel 0.11.1 for numerical proposals. Accept final signs, assignments or separating weights only in exact arithmetic.

If the two boundary relaxations have a common rational point, also test the archived PPT moments against the 30,000 six-copy equations at seed 113006. First seek an exact separator using only the 24 three-copy variables and dyadic outer bounds on other coordinates. Also project the previous six-copy equations and split-cone directions onto the 818 shared Fourier coordinates and try a pinned extension. Record which extra conditions can be verified on a common assignment. Keep the same per-pass budget.

For a PPT point passing the projected rows, test a simultaneous lift to the original six-copy equations and split Grams. Run the previous sum-distance Fourier search with its 24 third moments fixed exactly, at most twelve LP iterations with the existing 135-second iteration cutoff and 240-second process timeout. A failed sufficient LP has no consequence for unrestricted existence.

## Exact three- and four-copy result

The 64,990-coordinate assignment published at `6dd00d3` fails 18 original three-copy PSD blocks and 44 blocks after partial transpose. One contradiction has a direct measurement interpretation. At each of four specified sites, project three copies onto the alternating subspace. At each of the seven remaining sites project onto the symmetric subspace. Average the event probability over choices of the four sites. The assignment gives the exact value

    -601830513184836083 / 59507787110400000000000000.

Every state gives this event nonnegative probability. Each product is an orthogonal projector on distinct sites and averaging preserves positivity. With eight alternating sites the assigned probability is also negative. The independently recomputed values for every alternating-site count appear in the [replay](replay.json).

The 24 shared third moments of the archived positive-partial-transpose (PPT) witness *do* extend to the 2,048 four-copy Fourier blocks. The first extension violates one equality and twelve inequalities projected from the earlier six-copy model. A second extension satisfies the projected equality and all 2,566 projected inequalities. Both extensions retain the same 24 rational third moments. The [second assignment](projected.json) is given by permutation-word keys, so equal contractions always share one entry.

For the two coordinate systems, let the normalized local Schur basis elements be the standard matrix units tensored with normalized identities on the multiplicity spaces. Expanding an **unnormalized** unit in the six site permutations and evaluating its eleven-site product yields the corresponding charge-space matrix element. Transposing all local off-diagonal units together preserves the signed-orbit variables. The model's weight for occupation vector n equals this entry times four times the multinomial coefficient for n. Site averaging groups the expansion into 4,368 counts of permutations. The exact Schmidt rule reduces each count to a fixed power of one third times either one or one of the 24 terminal moments. Conversely, tracing each local permutation against a normalized unit yields an entry of the trivial, sign or standard representation. Multiplying these characters and summing the signed weights reconstructs the contractions. The two transforms compose to the identity on the constant and all 24 moment columns.

The independent projector check groups permutations by their total number l of odd factors. For a fixed l, averaging their product of signs over choices of a alternating sites gives the coefficient of x^a in (1−x)^l(1+x)^(11−l), divided by the number of a-site subsets. The checker uses a separate reverse-order Schmidt contraction. On both the old assignment and the positive replacement it tests all 1,241 principal minors of the 303 matrices. For the replacement it independently reconstructs the four-copy boundary entries, verifies all 31 nonempty principal minors on each frequency class covering 2,048 labeled masks, and checks all 818 order bounds. These data certify consistency of the tested moment conditions. Realization by one pure eleven-qutrit state remains open.

## Reproduction

Build the mirrors, order and width helpers with the commands in the [shared-boundary experiment](../four-copy-shared-boundary/README.md#reproduction). Use Python 3.12 or later, NumPy, SciPy, SymPy and Clarabel 0.11.1. From the repository root, choose one available CPU.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
run_ame() { taskset -c 0 timeout 240s prlimit --as=1073741824 python3 -B "$@"; }
d=experiments/three-copy-positivity-bridge
run_ame "$d/check.py"
run_ame "$d/boundary.py" /tmp/ame113-order-bounds
run_ame "$d/projected.py" /tmp/ame113-mirrors /tmp/ame113-order-bounds
run_ame "$d/replay.py" /tmp/ame113-split-widths --boundary "$d/projected.json"
run_ame experiments/four-copy-shared-boundary/coupled.py /tmp/ame113-mirrors /tmp/ame113-order-bounds "$d/projected.json" "$d/lift.json" --distance sum --pin-third
```

The exact six-copy lift succeeded in one LP pass. Test its 818 fixed Fourier coordinates with the same 3,960 single-site sector tests and 180 collective projections used at the input revision. Use the existing sector search and its limits from this new starting assignment. Verify recovered coordinates by independently regenerated wiring and Gram elimination as well as the three-copy PPT checks.

## Simultaneous lift to higher moments

Allowing the fourth moments to move while keeping all 24 third moments fixed gave an exact assignment on 64,947 coordinates after the first sum-distance LP. No additional Fourier cuts were needed. The sector search then introduced its 43 additional coordinates. Keeping every numerator at its reference value left three failed constant constraints. Releasing those numerators and adding the collective constraints produced the [64,990-coordinate rational assignment](collective-assignment.json.gz). The old sector and collective tests and the new PPT test now apply to the same third moments.

```sh
run_ame experiments/joint-single-site-sectors/search_joint.py /tmp/ame113-mirrors /tmp/ame113-order-bounds --start "$d/lift.json.gz" --collective --output "$d/collective.json"
run_ame "$d/joint_replay.py" /tmp/ame113-split-widths "$d/collective-assignment.json.gz" --sectors
```

The earlier search outputs and the final replay are retained for comparison. The 30,000 sampled antisymmetrizer equations include 5,940 nonempty rows after reduction. The replay reconstructs all terminal indices and checks the equations, width bounds, 284 reflection signs, 445 closure inequalities, 18,960 split Gram tests, 16 boundary partitions, 3,960 signed determinants and 180 collective projections. It extracts the actual 818 shared coordinates from the same assignment and passes them through the exact PPT and four-copy principal-minor checks. The [full replay](joint-replay.json) records the counts and minimum collective slacks. No state amplitudes enter the certificate.
