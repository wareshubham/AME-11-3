# Local assignment — price mass columns of the normalized four-copy dual

Use the common-law equations frozen at aa50fb8 and the search script in this directory. The hypothesis is that the necessary linear constraints admit a Farkas contradiction. The previous elastic run introduced primal rows. This search starts with every original row available to the dual and every free-moment cancellation enforced. It activates one mass column per shape, minimizes the signed target with an L1 multiplier budget of one, then checks every omitted mass coefficient. Add up to 256 negative columns per round, ordered by violation and then index. A negative target during pricing can be spurious. This is a deterministic search with no random seed.

On the local 64 GB Linux machine, use the environment from the common-law run. Before execution check main for an equivalent registration. Record pickup, commit, command, parameters and output path when actually starting. From the repository root run

```bash
set -eu
export PYTHONPATH="$PWD/experiments"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
out=$(mktemp -d "$PWD/../ame113-dual-pricing-XXXXXXXX")
job=handovers/four-copy-dual-pricing/search.py
git rev-parse HEAD > "$out/revision.txt"
sha256sum "$job" experiments/four_copy_common_law.py > "$out/hashes.txt"
python3 -B "$job" > "$out/pricing-control.log" 2>&1
timeout 300s prlimit --as=17179869184 python3 -B experiments/four_copy_common_law.py --control > "$out/model-control.log" 2>&1
rc=0
python3 -B handovers/ame113-local/measure.py "$out/resources.txt" timeout -k 15s 2400s prlimit --as=17179869184 python3 -uB "$job" --output "$out/rounds.json" > "$out/search.log" 2>&1 || rc=$?
echo "$rc" > "$out/exit-code.txt"
```

Limits are one worker, 16 rounds, 120 seconds per LP, 40 minutes total for the search and 16 GiB address space. Retain timeout records and logs. The toy controls cover a negative restricted target removed by an omitted column and a true contradiction with a free variable. The model control exercises the repository's exact verifier.

Return the rational multipliers if found. Independently expand the unscaled original rows and verify nonnegative inequality multipliers, exact cancellation on all 680 free columns, nonnegative coefficients on all 10,282 masses, and a strictly negative target. Retain the per-family physical derivation for independent review before claiming unrestricted nonexistence. A zero objective, timeout, numerical ray or unsuccessful reconstruction is inconclusive. Publish the logs, resource measurements, round summaries and any certificate on main.
