# Local search with the new paired-swap variance identity

Test existence of a four-copy count law satisfying the full overlap Gram constraints and the equality at 4b284cf. This is a distinct conic feasibility problem from the common-law dual pricing assignment at 67db8c9. Include all count bundles, set the auxiliary margin to zero, and use the old certificate only for scaling. The earlier replay checked one point. This run searches across all allowed weights. Deterministic, no random seed. The wrapper retains the solver dual in its scaled cone coordinates for possible reconstruction.

Register actual pickup and check main for a duplicate before starting. On the 64 GB local machine use the previous full Gram solver environment, including Clarabel with faer support, SciPy and python-flint. From the repository root run the following. The conic solve has a 20-minute internal and 30-minute external limit. Recovery and replay have ten minutes each. Use at most 24 GiB address space per process and two solver threads. Return logs and peak memory even on failure.

```bash
set -eu
export PYTHONPATH="$PWD/experiments" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
out=$(mktemp -d "$PWD/../ame-variance-gram-XXXXXXXX")
job=handovers/four-copy-variance-gram/search.py
seed=certificates/four_copy_full_gram_sdp.json.gz
git rev-parse HEAD > "$out/revision.txt"
sha256sum "$job" "$seed" experiments/four_copy_full_gram_sdp.py > "$out/hashes.txt"
python3 -B "$job" --control > "$out/control.log"
export AME_VARIANCE_DUAL="$out/scaled-dual.json.gz"
rc=0
python3 handovers/ame113-local/measure.py "$out/resources.txt" timeout -k 15s 1800s prlimit --as=25769803776 python3 -uB "$job" "$out/trial.gz" --seed "$seed" --full --reduce --fixed-margin 0 --seconds 1200 > "$out/solve.log" 2>&1 || rc=$?
echo "$rc" > "$out/solve.exit"
if test -s "$out/trial.gz" && python3 -c 'import gzip,json,sys; d=json.load(gzip.open(sys.argv[1])); sys.exit(not (d["solver"]["solver_status"] in ("Solved","AlmostSolved") and d["numerical_weights"]))' "$out/trial.gz"; then
  timeout -k 15s 600s prlimit --as=25769803776 python3 -uB "$job" "$out/exact.gz" --recover "$out/trial.gz" > "$out/recovery.log" 2>&1
  if test -s "$out/exact.gz"; then
    timeout -k 15s 600s prlimit --as=25769803776 python3 -uB "$job" "$out/exact.gz" --verify > "$out/replay.log" 2>&1
  fi
fi
```

A rational feasible point must pass all original rows and full PSD checks, plus an independent calculation of the variance row by enumerating the 252 five-subsets. Feasibility establishes compatibility of these necessary conditions. If the solver signals infeasibility, retain the scaled dual and logs. For a nonexistence claim reconstruct an exact rational separating combination in original coordinates, verify PSD dual blocks by exact arithmetic, all column signs and a strictly contradictory constant, and audit every physical constraint independently. Numerical rank reduction, scaling, and infeasibility status alone cannot certify a verdict. Record all other outcomes as inconclusive.

## Superseding run with six mixed covariance rows

Use the revision adding mixed.py. The script at 34ffd8f read the sign-twisted equal-sign component from raw certificate index 6 instead of 8. Any trial at that revision requires a fresh physical-row check. If the earlier run is already complete, retain it with that qualification. For the new local run use the same commands, limits and acceptance criteria above with `job=handovers/four-copy-variance-gram/mixed.py` and a fresh output directory. Hash search.py as well. This single run includes the corrected variance equality and all six intersection rows in bc2dafe. It supersedes a pending variance-only launch. The control checks the raw sector traces and compares all six polynomial coefficients to exhaustive labeled cut counts on three test sign profiles. Replay each mixed equality independently with the raw sector table on any rational candidate. Archive certificates only after checking original uncompressed rows. Pickup requires a registration or run artifact.

## Include the five antisymmetric purity lower bounds

Use mixed.py from this revision for a pending launch. For each size 6 through 10 it also enforces the lower-right diagonal inequality of the joint antisymmetric Gram in proofs/joint-antisymmetric-copy-gram.md. These five necessary inequalities are independent of the three-copy witness chosen. The off-diagonal entries involving a free three-copy law are outside this run. Use the same command, budget and output checks described above. The control verifies the corrected eight-site exact purity digest. For a returned point independently recompute the five signed subset expectations with the raw minus-minus lines 5 and 8. Preserve any already running earlier trial under its original revision.

## Pooled PSD blocks from overlapping subsets

Use the revision containing pooled.py for a pending mixed.py launch. Record its hash with the other inputs and use SymPy for the exact principal-minor checks. The five new PSD blocks retain all pooled entries from equation (1) at 4774974 for sizes 6 through 10. Keep the fixed margin at zero. The wrapper symmetrizes the two pair orders, valid for the exchange-invariant laws of this solver. The control reproduces the published zero-minor counts of the archived seed. On any proposed exact point, independently verify all 57 nonempty principal minors using the original unsymmetrized count formula as well as all previous checks. The enlarged three-copy blocks require additional variables and are outside this run. Reuse the same time and memory limits and a fresh output directory. Preserve any earlier completed or in-progress run with its own revision.

## Labeled signs on the extra sites

For a pending mixed.py launch use the revision adding unpooled.py, and hash that file as well. Include the five exact-word Gram matrices from the parity reduction at facad60. On the complement of the shared sites prescribe both minus sets exactly. This is an invertible change of basis on the parity-allowed vectors. The three-copy law remains free outside this four-copy search. Keep the same commands, seed, limits, original constraints, zero margin, and return criteria. Supersede only a pending launch. Preserve an earlier running trial and check its exact output against the new blocks before scheduling another solve. The control must reproduce ranks 16, 8, 4, 2, 1 on the archived four-copy law. On a proposed exact point independently replay the labeled-subset intersection formula (1) at facad60 for every size, including its redundant rows. A negative direction rejects that point. A universal contradiction requires the full original-coordinate dual checks above.
