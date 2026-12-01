# Local assignment — enforce the Haar bounds during the search

Run after the queued joint-profile audit. Check for a later claim or return before starting. At fc01b8b the 12 conditional-moment inequalities were tested on previously generated candidates. Here they constrain both the aggregate solve and the exact replay from round one. The existing helper already accounts for pair-exchange normalization. A fresh search avoids replaying old bases as if they had satisfied the stronger bounds. It starts with the covariance directions supplied by the original postselection seed and may derive new covariance and detailed-lift cuts.

Use a clean checkout of the handover commit, the local Python environment from the projection-cap manifest, and the repository root. Record the exact handover commit, versions and input hashes before execution. The hypothesis is infeasibility of these necessary conditions for unrestricted AME(11,3). The deterministic budget is three rounds, one process, 8 GiB address space, 125 seconds per primal or dual call, and 30 minutes overall. Preserve every exit code and archive any partial report.

```bash
set -eu
export PYTHONPATH="$PWD/experiments${PYTHONPATH:+:$PYTHONPATH}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
out=$(mktemp -d /tmp/ame113-active-haar-XXXXXXXX)
echo "$out"
exe=handovers/four-copy-haar-search/search.py
{ git rev-parse HEAD; date -u; python3 --version; sha256sum "$exe" experiments/four_copy_conditional_moment.py experiments/four_copy_harmonic_lift.py experiments/four-copy-postselection-scaled-2026-11-30/result.json; } > "$out/manifest.txt"
timeout 300s prlimit --as=8589934592 python3 -B experiments/verify_four_copy_conditional_moment.py > "$out/haar-control.log" 2>&1
timeout 300s prlimit --as=8589934592 python3 -B experiments/four_copy_harmonic_lift.py --control > "$out/lift-controls.log" 2>&1
rc=0
python3 -B handovers/ame113-local/measure.py "$out/resources.txt" timeout -k 15s 1800s prlimit --as=8589934592 python3 -uB "$exe" --output "$out/result.json" > "$out/search.log" 2>&1 || rc=$?
echo "$rc" > "$out/exit-code.txt"
if test -s "$out/result.json"; then
  rc=0
  timeout 300s prlimit --as=8589934592 python3 -B "$exe" --verify "$out/result.json" > "$out/replay.log" 2>&1 || rc=$?
  echo "$rc" > "$out/replay-exit-code.txt"
fi
```

Return the controls, logs, resource report, exact certificate if any and a scope statement. For a claimed obstruction, independently reconstruct every inequality used by the dual, check each multiplier and every column with rational arithmetic, and audit the Haar and other reductions before claiming nonexistence. For a feasible basis, report its round, which covariance blocks passed, and whether it has a detailed lift. A timeout or numerical optimum alone leaves feasibility unresolved. Even a joint feasible law needs a separate physical realization.
