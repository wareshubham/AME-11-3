#!/usr/bin/env bash
set -eu
export PYTHONPATH="$PWD:$PWD/experiments:/home/shubhubuntu/ame113-paired-swaps-20261130/deps"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONHASHSEED=0
scratch="$HOME/ame113-polar-replay-20261201"
dest=experiments/unrestricted-polar-resume-2026-12-01
mkdir -p "$scratch/baseline" "$scratch/continuation" "$dest"
python3 -B handovers/ame113-local/measure.py "$scratch/baseline/resources.txt" timeout -k 15s 275s prlimit --as=8589934592 python3 -uB experiments/unrestricted_polar.py --output "$scratch/baseline/result.json" --candidate "$scratch/baseline/candidate.npy" > "$scratch/baseline/search.log" 2>&1
python3 -B - "$scratch/baseline" <<'PY'
from hashlib import sha256
import json
from pathlib import Path
import sys
candidate = Path(sys.argv[1]) / "candidate.npy"
prior = json.loads(Path("experiments/unrestricted-polar-2026-12-01/result.json").read_text())
digest = sha256(candidate.read_bytes()).hexdigest()
if digest != prior["candidate_sha256"]:
    raise ValueError(f"Baseline candidate hash differs: {digest}")
print(f"Baseline hash reproduced: {digest}")
PY
rc=0
python3 -B handovers/ame113-local/measure.py "$scratch/continuation/resources.txt" timeout -k 15s 200s prlimit --as=8589934592 python3 -uB experiments/unrestricted_polar.py --initial "$scratch/baseline/candidate.npy" --updates 24 --seconds-per-seed 175 --output "$scratch/continuation/result.json" --candidate "$scratch/continuation/candidate.npy" > "$scratch/continuation/search.log" 2>&1 || rc=$?
echo "$rc" > "$scratch/continuation/exit-code.txt"
for f in resources.txt result.json search.log exit-code.txt; do cp "$scratch/continuation/$f" "$dest/"; done
if ((rc)); then exit "$rc"; fi
python3 -B - "$scratch/continuation" > "$dest/verification.json" <<'PY'
from hashlib import sha256
import json
from pathlib import Path
import sys
import numpy as np
from evaluator.numerical import evaluate
root = Path(sys.argv[1])
candidate = root / "candidate.npy"
report = json.loads((root / "result.json").read_text())
digest = sha256(candidate.read_bytes()).hexdigest()
score = evaluate(np.load(candidate, allow_pickle=False))
if digest != report["candidate_sha256"] or score["cut_count"] != 462:
    raise ValueError("Candidate hash or cut count differs")
for name in ("max_defect", "mean_defect"):
    if abs(score[name] - report[f"best_{name}"]) > 1e-14:
        raise ValueError(f"{name} did not replay")
print(json.dumps({key: score[key] for key in ("max_defect", "mean_defect", "cut_count", "certified")} | {"candidate_sha256": digest}, indent=2))
PY
