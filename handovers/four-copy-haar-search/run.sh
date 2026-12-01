#!/usr/bin/env bash
set -euo pipefail

repo=$(git rev-parse --show-toplevel)
registration="$repo/${1:-experiments/four-copy-haar-active-2026-12-01.manifest.json}"
mapfile -t job < <(python3 -B - "$registration" <<'PY'
import json, sys
m = json.load(open(sys.argv[1]))
b = m["budget"]
print(m["input_commit"], m["artifacts"]["wsl_run_directory"], m["linux_environment"]["dependency_prefix"],
      b["search_wall_seconds"], b["control_wall_seconds"], b["replay_wall_seconds"],
      b["address_space_bytes"], b["kill_grace_seconds"],
      "coupled" if m["parameters"].get("coupled_haar") else "baseline", m["parameters"]["method"],
      int(bool(m["parameters"].get("outer_fourth"))), int(bool(m["parameters"].get("coordinate_start"))), sep="\n")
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
    printf '%s\n' "$rc" > "$out/launcher-exit-code.txt"
    date -u +%FT%TZ > "$out/finished-utc.txt"
}
trap finish EXIT
date -u +%FT%TZ > "$out/started-utc.txt"

git clone --quiet --shared --no-checkout "$repo" "$root/checkout"
cd "$root/checkout"
git -c core.autocrlf=false switch --quiet --detach "$input"
export PYTHONPATH="$PWD/experiments:${job[2]}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B - "$registration" <<'PY' > "$out/manifest.txt"
import hashlib, json, pathlib, platform, subprocess, sys
import flint, numpy, scipy
m = json.loads(pathlib.Path(sys.argv[1]).read_text())
revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
versions = {"python": platform.python_version(), "numpy": numpy.__version__,
            "scipy": scipy.__version__, "python_flint": flint.__version__}
if revision != m["input_commit"] or any(m["parameters"][k] != v for k, v in versions.items()):
    raise SystemExit("Frozen version mismatch")
for path, digest in m["input_sha256"].items():
    if hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Frozen input hash mismatch: {path}")
print(json.dumps({"input_commit": revision, **versions}, indent=2))
PY

for control in haar lift; do
    rc=0
    if test "$control" = haar; then
        options=(experiments/verify_four_copy_conditional_moment.py)
    else
        options=(experiments/four_copy_harmonic_lift.py --control)
    fi
    timeout -k "${job[7]}s" "${job[4]}s" prlimit --as="${job[6]}" python3 -B "${options[@]}" \
        > "$out/$control-control.log" 2>&1 || rc=$?
    printf '%s\n' "$rc" > "$out/$control-control-exit-code.txt"
    if ((rc)); then exit "$rc"; fi
done

exe=handovers/four-copy-haar-search/search.py
flags=()
if test "${job[8]}" = coupled; then flags+=(--coupled-haar); fi
if test "${job[10]}" = 1; then flags+=(--outer-fourth); fi
method=()
if test "${job[9]}" != highs-ds; then method=(--method "${job[9]}"); fi
if test "${job[11]}" = 1; then method+=(--coordinate-start); fi
rc=0
python3 -B handovers/ame113-local/measure.py "$out/resources.txt" timeout -k "${job[7]}s" "${job[3]}s" \
    prlimit --as="${job[6]}" python3 -uB "$exe" "${flags[@]}" "${method[@]}" --output "$out/result.json" > "$out/search.log" 2>&1 || rc=$?
printf '%s\n' "$rc" > "$out/exit-code.txt"
if test -s "$out/result.json"; then
    replay=0
    timeout -k "${job[7]}s" "${job[5]}s" prlimit --as="${job[6]}" python3 -B "$exe" "${flags[@]}" --verify "$out/result.json" \
        > "$out/replay.log" 2>&1 || replay=$?
    printf '%s\n' "$replay" > "$out/replay-exit-code.txt"
fi
exit "$rc"
