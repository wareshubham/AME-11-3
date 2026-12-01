# Local assignment — adjacent Haar moments in the active solver

Queue behind the outstanding balanced-cut projection. First check for a later registration or return of this same search. The three local laws at 2d6ec51 satisfy the older Haar rows and fail the subsequent seven-site upper bound. This search activates all ten propagated adjacent-moment rows, together with the rational directions from that return rounded to denominators at most 1024. Every rational direction is a valid test independently of how it was chosen. The original twelve bounds, covariance tests and detailed lift checks stay active. The evaluator starts a new basis from the registered postselection seed.

From a clean Linux checkout of the handover commit with the same Python dependencies as the active-Haar run:

```bash
set -eu
out=$(mktemp -d /tmp/ame113-adjacent-haar-XXXXXXXX)
echo "$out"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export PYTHONPATH="$PWD/experiments${PYTHONPATH:+:$PYTHONPATH}"
exe=handovers/four-copy-haar-search/search.py
{ git rev-parse HEAD; date -u; python3 --version; sha256sum "$exe" handovers/four-copy-haar-search/coupling.py experiments/four-copy-haar-active-2026-12-01/independent-verification.json; } > "$out/manifest.txt"
timeout 300s prlimit --as=8589934592 python3 -B experiments/verify_four_copy_conditional_moment.py > "$out/control.log" 2>&1
timeout 300s prlimit --as=8589934592 python3 -B experiments/four_copy_harmonic_lift.py --control >> "$out/control.log" 2>&1
rc=0
python3 -B handovers/ame113-local/measure.py "$out/resources.txt" timeout -k 15s 1800s prlimit --as=8589934592 python3 -uB "$exe" --coupled-haar --output "$out/result.json" > "$out/search.log" 2>&1 || rc=$?
echo "$rc" > "$out/exit-code.txt"
if test -s "$out/result.json"; then
  rc=0
  timeout 300s prlimit --as=8589934592 python3 -B "$exe" --coupled-haar --verify "$out/result.json" > "$out/replay.log" 2>&1 || rc=$?
  echo "$rc" > "$out/replay-exit-code.txt"
fi
```

Budget: one worker, three rounds, at most 125 seconds per primal or dual solve, 30 minutes total search and 8 GiB address space. Archive the exact status and logs. Independently reconstruct each candidate or Farkas certificate with the new rows active, including the sign-dependent choice of the endpoint for the auxiliary moment. For a feasible candidate audit all covariance blocks and report detailed-lift status. A lift exclusion alone rules out its own point. A proposed global infeasibility certificate must also pass an independent audit of all necessary inequalities before claiming AME nonexistence.
