#!/usr/bin/env bash
set -euo pipefail

repo=$(git rev-parse --show-toplevel)
registration="$repo/experiments/four-copy-contractions-completion-2026-11-30.manifest.json"
input=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["input_commit"])' "$registration")
out=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["artifacts"]["wsl_run_directory"])' "$registration")
root=$(dirname "$out")
mkdir "$root"
mkdir "$out" "$root/checkout"
echo "Run directory $out"

finish() {
    local rc=$?
    printf '%s\n' "$rc" > "$out/exit-code.txt"
    date -u +%FT%TZ > "$out/finished-utc.txt"
}
trap finish EXIT
date -u +%FT%TZ > "$out/started-utc.txt"
{ printf '%s\n' "$input"; python3 --version; cat "$out/started-utc.txt"; } > "$out/manifest.txt"
git -C "$repo" archive "$input" | tar -xf - -C "$root/checkout"
cd "$root/checkout"
python3 - "$registration" <<'PY'
import hashlib, json, pathlib, sys
registration = json.loads(pathlib.Path(sys.argv[1]).read_text())
for name, digest in registration["input_sha256"].items():
    if hashlib.sha256(pathlib.Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Frozen input hash mismatch: {name}")
PY

cd handovers/four-copy-contractions
python3 -B controls.py > "$out/controls.log" 2>&1
python3 -B search.py --sites 4 --dimension 2 --support 3 --out "$out/four-qubit.json"
python3 -B search.py --sites 4 --dimension 2 --verify --out "$out/four-qubit.json" \
    > "$out/four-qubit-verification.txt"
test "$(cat "$out/four-qubit-verification.txt")" = "-3/16"
python3 -B ../ame113-local/measure.py "$out/resources.txt" timeout -k 30s 7200s \
    prlimit --as=12884901888 python3 -uB search.py --support 10 --out "$out/result.json" \
    > "$out/search.log" 2>&1
