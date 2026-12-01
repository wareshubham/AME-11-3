#!/usr/bin/env bash
set -euo pipefail

repo=$(git rev-parse --show-toplevel)
registration="$repo/experiments/four-copy-joint-profile-2026-12-01.manifest.json"
mapfile -t job < <(python3 -B - "$registration" <<'PY'
import json, sys
m = json.load(open(sys.argv[1]))
b = m["budget"]
print(m["input_commit"], m["handover_commit"], m["artifacts"]["wsl_run_directory"],
      m["parameters"]["witness"], b["wall_seconds"], b["kill_grace_seconds"],
      b["address_space_bytes"], sep="\n")
PY
)
input=${job[0]}
handover=${job[1]}
out=${job[2]}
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

git clone --quiet --shared --no-checkout "$repo" "$root/source"
git -C "$root/source" -c core.autocrlf=false switch --quiet --detach "$input"
git -C "$repo" show "$handover:handovers/four-copy-joint-profile/check.py" > "$root/check.py"
git -C "$repo" show "$handover:handovers/ame113-local/measure.py" > "$root/measure.py"
python3 -B - "$registration" "$root" <<'PY' > "$out/manifest.txt"
import hashlib, json, pathlib, platform, subprocess, sys
m = json.loads(pathlib.Path(sys.argv[1]).read_text())
root = pathlib.Path(sys.argv[2])
source = root / "source"
revision = subprocess.check_output(["git", "-C", str(source), "rev-parse", "HEAD"], text=True).strip()
if revision != m["input_commit"] or platform.python_version() != m["parameters"]["python"]:
    raise SystemExit("Frozen version mismatch")
for rev, files in m["input_sha256_by_commit"].items():
    for path, digest in files.items():
        local = source / path if rev == revision else root / pathlib.Path(path).name
        if hashlib.sha256(local.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Frozen input hash mismatch: {path}")
print(json.dumps({"input_commit": revision, "handover_commit": m["handover_commit"],
                  "python": platform.python_version()}, indent=2))
PY

cd "$root/source"
export PYTHONPATH="$PWD/experiments"
python3 -B "$root/measure.py" "$out/resources.txt" timeout -k "${job[5]}s" "${job[4]}s" \
    prlimit --as="${job[6]}" python3 -uBS "$root/check.py" "${job[3]}" \
    > "$out/result.jsonl" 2> "$out/stderr.log"
