# Local assignment — test aggregate harmonic masses and their detailed lifts

Ready after the registered full contraction completion. Check main and research branches for a subsequent claim or return before starting. Use the evaluator and all dependencies from commit 37444b5, and the Python environment from the registered antisymmetric-reference experiment. This addresses the 260-second monolithic dual-simplex timeout with a different formulation. It searches first over aggregate masses and tests whether each candidate can come from detailed nonnegative probabilities. An exact failed lift can supply a necessary inequality for the next aggregate solve.

Run from the repository root in Bash on the local Linux guest. Verify the pinned files by running against a detached checkout of 37444b5. Set PYTHONPATH to the pinned local dependency directory as in the preceding manifest. Record the input, installed versions, result, replay and resource report. One process, 8 GiB address space, 30-minute wall budget and three search rounds. Controls and replay each have a separate five-minute wall budget.

```bash
set -eu
test "$(git rev-parse HEAD)" = "$(git rev-parse '37444b5^{commit}')"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
out=$(mktemp -d /tmp/ame113-harmonic-lift-XXXXXXXX)
echo "$out"
{ git rev-parse HEAD; date -u; python3 --version; python3 -c 'import numpy,scipy,flint; print(numpy.__version__, scipy.__version__, flint.__version__)'; } > "$out/manifest.txt"
exe=experiments/four_copy_harmonic_lift.py
timeout -k 15s 300s prlimit --as=8589934592 python3 -uB "$exe" --control > "$out/control.log" 2>&1
rc=0
python3 -B handovers/ame113-local/measure.py "$out/resources.txt" timeout -k 15s 1800s \
  prlimit --as=8589934592 python3 -uB "$exe" --seconds 125 --rounds 3 --solver highs-ds \
  --prior experiments/four-copy-postselection-scaled-2026-11-30/result.json \
  --output "$out/result.json" > "$out/search.log" 2>&1 || rc=$?
echo "$rc" > "$out/exit-code.txt"
if test -s "$out/result.json"; then
  replay=0
  timeout -k 15s 300s prlimit --as=8589934592 python3 -B "$exe" --verify "$out/result.json" > "$out/replay.log" 2>&1 || replay=$?
  echo "$replay" > "$out/replay-exit-code.txt"
fi
```

Return the compact artifacts and actual status to main. Remove machine-specific paths or credentials from environment metadata before committing. For a proposed obstruction independently check all learned lift inequalities on the full detailed column set, covariance directions, exact final dual, and applicability to arbitrary eleven-qutrit pure tensors. A failed lift rejects that aggregate point alone. A successful joint law establishes feasibility of these conditions alone. Timeout, failed reconstruction, or an unreplayed solver status is inconclusive.
