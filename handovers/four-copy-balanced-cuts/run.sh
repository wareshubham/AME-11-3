#!/usr/bin/env bash
set -euo pipefail

repo=$(git rev-parse --show-toplevel)
registration="$repo/experiments/four-copy-balanced-projection-2026-12-01.manifest.json"
mapfile -t job < <(python3 -B - "$registration" <<'PY'
import json, sys
m = json.load(open(sys.argv[1]))
b = m["budget"]
print(m["input_commit"], m["artifacts"]["wsl_run_directory"],
      b["wall_seconds"], b["kill_grace_seconds"], b["address_space_bytes_per_process"], sep="\n")
PY
)
input=${job[0]}
out=${job[1]}
root=$(dirname "$out")
mkdir "$root"
mkdir "$out"
printf 'Run directory %s\n' "$out"
finish() {
    local rc=$?
    printf '%s\n' "$rc" > "$out/exit-code.txt"
    date -u +%FT%TZ > "$out/finished-utc.txt"
}
trap finish EXIT
date -u +%FT%TZ > "$out/started-utc.txt"

git clone --quiet --shared --no-checkout "$repo" "$root/checkout"
cd "$root/checkout"
git -c core.autocrlf=false switch --quiet --detach "$input"
python3 -B - "$registration" <<'PY' > "$out/manifest.txt"
import hashlib, json, pathlib, platform, subprocess, sys
m = json.loads(pathlib.Path(sys.argv[1]).read_text())
revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
if revision != m["input_commit"] or platform.python_version() != m["parameters"]["python"]:
    raise SystemExit("Frozen version mismatch")
for path, digest in m["input_sha256"].items():
    if hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Frozen input hash mismatch: {path}")
print(json.dumps({"input_commit": revision, "python": platform.python_version()}, indent=2))
PY
zig=/home/shubhubuntu/ame113-four-copy-completion-20261130/toolchain/ziglang/zig
test "$("$zig" version)" = 0.15.2
"$zig" version > "$out/compiler.txt"
"$zig" c++ -std=c++20 -O3 experiments/four_copy_contraction_rows.cpp -o "$root/rows" > "$out/compile.log" 2>&1
export PYTHONPATH="$PWD/experiments:$PWD/handovers/four-copy-contractions"
exe=handovers/four-copy-balanced-cuts/project.py
python3 -B "$exe" "$root/rows" --support 2 > "$out/control.json" 2> "$out/control.log"

python3 -B handovers/ame113-local/measure.py "$out/resources.txt" timeout -k "${job[3]}s" "${job[2]}s" \
    prlimit --as="${job[4]}" python3 -uB "$exe" "$root/rows" --support 10 \
    > "$out/projection.json" 2> "$out/search.log"
