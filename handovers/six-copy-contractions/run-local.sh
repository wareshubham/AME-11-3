#!/usr/bin/env bash
# Run once on the local Linux/WSL machine and preserve partial results on timeout.
set -eu
script_dir=$(cd -- "$(dirname -- "$0")" && pwd)
job="$script_dir/search.py"
out=$(mktemp -d "${TMPDIR:-/tmp}/ame-six-copy-XXXXXXXX")
echo "Run directory: $out"
git -C "$script_dir" rev-parse HEAD > "$out/revision.txt"
sha256sum "$job" > "$out/hash.txt"
git -C "$script_dir" diff HEAD -- search.py > "$out/driver.diff"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONHASHSEED=0
python3 --version > "$out/versions.txt"
python3 -c 'import numpy; print("NumPy", numpy.__version__)' >> "$out/versions.txt"
python3 -B "$job" --control > "$out/controls.log" 2>&1
cmd=(timeout -k 15s 2400s prlimit --as=17179869184 python3 -uB "$job" --rows 30000 --seed 113006 --out "$out/return.json")
printf '%q ' "${cmd[@]}" > "$out/command.txt"
printf '\n' >> "$out/command.txt"
rc=0
/usr/bin/time -v -o "$out/resources.txt" "${cmd[@]}" > "$out/stdout" 2> "$out/stderr" || rc=$?
echo "$rc" > "$out/exit.txt"
if [[ "$rc" -eq 0 ]]; then
    status=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["status"])' "$out/return.json")
    if [[ "$status" == candidate ]]; then
        python3 -B "$job" --verify "$out/return.json" > "$out/replay.log"
    fi
fi
exit "$rc"
