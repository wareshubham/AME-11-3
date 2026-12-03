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
