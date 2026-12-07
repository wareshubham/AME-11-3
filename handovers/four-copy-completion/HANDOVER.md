# Local job — finish the interrupted four-copy enumeration

**Completed and independently replayed.** All 165,690 ten-site background orbits were covered. The four-copy equations are consistent over the rationals with rank 49,400. Unrestricted AME(11,3) remains open. [Full result and independent replay](../../results/four-copy-contractions-completion-2026-11-30.md)

The preceding 30-minute job reached 160,009 of 165,690 background orbits. Its last line records counts only. The completion run restarted the unchanged evaluator with a two-hour wall budget and a 12 GiB address-space cap. Use one local process and no random seed. Any unrestricted AME state must satisfy all the equations in this run.

Run the following in Bash from the repository root at the commit containing this handover. The evaluator is pinned to the version registered at cc23da8. The command checks both input hashes, runs the existing exact tensor controls and verifies the four-qubit contradiction before starting. Save the actual return status even on timeout.

```bash
set -eu
python3 - <<'PY'
import hashlib,json,pathlib
p=pathlib.Path('experiments/four-copy-contractions-full-2026-11-30.manifest.json')
for name, digest in json.loads(p.read_text())['input_sha256'].items():
    assert hashlib.sha256(pathlib.Path(name).read_bytes()).hexdigest()==digest
PY
cd handovers/four-copy-contractions
mkdir -p runs
out=$(mktemp -d runs/completion-XXXXXXXX)
echo "Run directory $PWD/$out"
{ git rev-parse HEAD; python3 --version; date -u; } > "$out/manifest.txt"
python3 -B controls.py > "$out/controls.log"
python3 -B search.py --sites 4 --dimension 2 --support 3 --out "$out/control.json"
test "$(python3 -B search.py --sites 4 --dimension 2 --verify --out "$out/control.json")" = "-3/16"
rc=0
python3 -B ../ame113-local/measure.py "$out/resources.txt" timeout -k 30s 7200s \
  prlimit --as=12884901888 python3 -uB search.py --support 10 --out "$out/result.json" \
  > "$out/search.log" 2>&1 || rc=$?
echo "$rc" > "$out/exit-code.txt"
```

Return the manifest, controls, result, compressed log, resources and exit code to main. For a completed consistent system, require all 165,690 orbits and independently replay the rational consistency and rank before marking the result verified. For a contradiction found at any point, independently reconstruct the signed combination using a different diagram reducer, verify the nonzero constant and audit the AME reduction. A timeout leaves the final question open. A consistent linear system alone supplies no state.
