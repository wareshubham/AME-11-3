#!/usr/bin/env bash
set -eu
cd -- "$(dirname -- "$0")"
mode=${1:-run}
case "$mode" in run|--check) ;; *) echo 'Usage: bash run-local.sh [--check]' >&2; exit 2 ;; esac
for tool in python3 prlimit timeout sha256sum; do command -v "$tool" >/dev/null; done
python3 -B - <<'PY'
from unrestricted_amplitudes import decide, problem
half = "(/ 1 2)"
bell = {(0,0):(half,half), (1,1):(half,half)}
for state, expected in [(bell, "sat"), ({(0,0):(1,0)}, "unsat")]:
    result = decide(problem(2, 2, state), 10, direct_smt=True)
    print("Control:", expected, "observed:", result)
    if result != expected:
        raise SystemExit("Solver control failed")
PY
available_kib=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
gib=$((1024**3))
available=$((available_kib * 1024))
# Respect visible ancestor cgroup v2 limits as well as machine memory.
cg=$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup)
dir=/sys/fs/cgroup${cg%/}
[[ -d "$dir" ]] || dir=/sys/fs/cgroup
while [[ "$dir" == /sys/fs/cgroup* ]]; do
    if [[ -r "$dir/memory.max" && -r "$dir/memory.current" ]]; then
        read -r limit < "$dir/memory.max"
        read -r used < "$dir/memory.current"
        if [[ "$limit" != max ]] && (( limit - used < available )); then available=$((limit-used)); fi
    fi
    dir=${dir%/*}
done
cap=$((available - 12*gib))
if (( cap > 48*gib )); then cap=$((48*gib)); fi
echo "Chosen address-space limit: $((cap / gib)) GiB (rounded down for display)"
if [[ "$mode" == --check ]]; then exit 0; fi
if (( cap <= 8*gib )); then echo 'Insufficient headroom to exceed the previous 8 GiB run.' >&2; exit 1; fi
mkdir -p runs
out=$(mktemp -d "runs/$(date -u +%Y%m%dT%H%M%SZ)-XXXXXX")
echo "Run directory: $PWD/$out"
{
    date -u
    uname -sm
    python3 --version
    python3 - <<'PY'
import ctypes, ctypes.util
lib=ctypes.CDLL(ctypes.util.find_library("z3") or "libz3.so.4")
lib.Z3_get_full_version.restype=ctypes.c_char_p
print("Z3",lib.Z3_get_full_version().decode())
PY
    sha256sum unrestricted_amplitudes.py run-local.sh measure.py
    echo "scope=all 462 cuts; tactic=smt; seed=solver default; solver_seconds=3600; wall_seconds=3900; kill_grace_seconds=30; address_space_bytes=$cap"
} > "$out/manifest.txt"
set +e
python3 -B measure.py "$out/resources.txt" timeout -k 30s 3900s prlimit --as="$cap" \
    python3 -uB unrestricted_amplitudes.py --direct-smt --seconds 3600 \
    --evidence "$out/evidence.smt2" > "$out/solver.log" 2>&1
rc=$?
set -e
echo "$rc" > "$out/exit-code.txt"
cat "$out/solver.log"
exit "$rc"
