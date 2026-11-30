#!/usr/bin/env bash
set -euo pipefail

repo=$(git rev-parse --show-toplevel)
registration="$repo/${1:-experiments/four-copy-harmonic-lift-2026-11-30.manifest.json}"
input=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["input_commit"])' "$registration")
out=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["artifacts"]["wsl_run_directory"])' "$registration")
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
test "$(git rev-parse HEAD)" = "$input"
mapfile -t environment < <(python3 -B - "$registration" <<'PY'
import json, sys
config = json.load(open(sys.argv[1]))["linux_environment"]
print(config["dependency_prefix"], config["blas_threads"], config["omp_threads"], sep="\n")
PY
)
export PYTHONPATH="${environment[0]}" OPENBLAS_NUM_THREADS="${environment[1]}" OMP_NUM_THREADS="${environment[2]}"
python3 -B - "$registration" <<'PY' > "$out/manifest.txt"
import hashlib, json, pathlib, platform, sys
import flint, numpy, scipy
registration = json.loads(pathlib.Path(sys.argv[1]).read_text())
for name, digest in registration["input_sha256"].items():
    if hashlib.sha256(pathlib.Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Frozen input hash mismatch: {name}")
versions = {"python": platform.python_version(), "numpy": numpy.__version__,
            "scipy": scipy.__version__, "python_flint": flint.__version__}
if any(version != registration["parameters"][name] for name, version in versions.items()):
    raise SystemExit(f"Pinned dependency mismatch: {versions}")
print(json.dumps({"input_commit": registration["input_commit"], **versions}, indent=2))
PY

exe=experiments/four_copy_harmonic_lift.py
mapfile -t limits < <(python3 -B - "$registration" <<'PY'
import json, sys
budget = json.load(open(sys.argv[1]))["budget"]
print(*(budget[key] for key in ("kill_grace_seconds", "search_wall_seconds", "control_wall_seconds",
                                 "replay_wall_seconds", "address_space_bytes")), sep="\n")
PY
)
mapfile -t options < <(python3 -B - "$registration" <<'PY'
import json, sys
registration = json.load(open(sys.argv[1]))
parameters, budget = registration["parameters"], registration["budget"]
options = ["--seconds", budget["solver_seconds_per_primal_or_dual"], "--rounds", budget["rounds"],
           "--solver", parameters["method"], "--solver-tolerance", parameters["tolerance"]]
seed = "resume" if "resume" in parameters else "prior"
options += ["--" + seed, parameters[seed]]
for flag in ("reference_spectral", "projection_caps", "aggregate_row_basis"):
    if parameters.get(flag):
        options.append("--" + flag.replace("_", "-"))
print(*options, sep="\n")
PY
)
control=0
timeout -k "${limits[0]}s" "${limits[2]}s" prlimit --as="${limits[4]}" python3 -uB "$exe" --control \
    > "$out/control.log" 2>&1 || control=$?
printf '%s\n' "$control" > "$out/control-exit-code.txt"
if ((control)); then exit "$control"; fi

rc=0
python3 -B handovers/ame113-local/measure.py "$out/resources.txt" timeout -k "${limits[0]}s" "${limits[1]}s" \
    prlimit --as="${limits[4]}" python3 -uB "$exe" "${options[@]}" \
    --output "$out/result.json" > "$out/search.log" 2>&1 || rc=$?
printf '%s\n' "$rc" > "$out/exit-code.txt"

if test -s "$out/result.json"; then
    replay=0
    timeout -k "${limits[0]}s" "${limits[3]}s" prlimit --as="${limits[4]}" python3 -B "$exe" --verify "$out/result.json" \
        > "$out/replay.log" 2>&1 || replay=$?
    printf '%s\n' "$replay" > "$out/replay-exit-code.txt"
fi
exit "$rc"
