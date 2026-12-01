# Local job — seek an exact common-law contradiction by generating violated rows

The expanded, linked and conic runs stopped before the first separation step. This distinct search begins with 128 signed inequalities, retains all physical columns, minimizes their maximum scaled violation, and adds up to 256 violated rows per round. The elastic program has a feasible starting assignment because its residual variable can grow. A positive numerical residual is only a search signal. Only an exact Farkas combination of original necessary rows, independent of the elastic variable and row subset, can certify a contradiction. A zero numerical residual leaves the physical question open.

Use the frozen CommonLaw model from d83b49b and this handover commit. Check for a later equivalent registration or result before launch. The separately registered Hamming-shell calculation has a different hypothesis. From the repository root on the local Linux machine, use the dependencies of the recent common-law run. Record the exact revision and any termination. One worker, 8 GiB address space, 12 rounds of up to 75 seconds, 20-minute wall limit.

```bash
set -eu
export PYTHONPATH="$PWD/experiments${PYTHONPATH:+:$PYTHONPATH}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
out=$(mktemp -d /tmp/ame113-elastic-XXXXXXXX)
echo "$out"
exe=handovers/four-copy-residual-search/search.py
{ git rev-parse HEAD; date -u; python3 --version; sha256sum "$exe" experiments/four_copy_common_law.py; } > "$out/manifest.txt"
python3 -B "$exe" > "$out/control.log" 2>&1
timeout 300s prlimit --as=8589934592 python3 -B experiments/four_copy_common_law.py --control >> "$out/control.log" 2>&1
rc=0
python3 -B handovers/ame113-local/measure.py "$out/resources.txt" timeout -k 15s 1200s prlimit --as=8589934592 python3 -uB "$exe" --output "$out/result.json" > "$out/search.log" 2>&1 || rc=$?
echo "$rc" > "$out/exit-code.txt"
```

For a candidate dual, independently expand the original rational rows, check all inequality signs, all 10,282 probability-column sums, exact cancellation on every free moment, and strictly negative target. Audit physical applicability before claiming unrestricted nonexistence. Archive resources, round counts, logs, original-row certificate and control results. If no dual is recovered, report inconclusive even when every tested row passes numerically.
