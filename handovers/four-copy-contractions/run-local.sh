#!/usr/bin/env bash
set -eu
cd -- "$(dirname -- "$0")"
for tool in python3 prlimit timeout sha256sum; do command -v "$tool" >/dev/null; done
mkdir -p runs
out=$(mktemp -d "runs/$(date -u +%Y%m%dT%H%M%SZ)-XXXXXX")
echo "Run directory: $PWD/$out"
{
  date -u
  git rev-parse HEAD
  python3 --version
  sha256sum search.py controls.py run-local.sh ../ame113-local/measure.py
  echo "n=11 d=3 background_support=4 seed=none seconds=7200 address_space_bytes=12884901888"
} > "$out/manifest.txt"
python3 -B controls.py > "$out/controls.log"
python3 -B search.py --sites 4 --dimension 2 --support 3 --out "$out/four-qubit.json"
python3 -B search.py --sites 4 --dimension 2 --verify --out "$out/four-qubit.json" >> "$out/controls.log"
set +e
python3 -B ../ame113-local/measure.py "$out/resources.txt" timeout -k 30s 7200s \
    prlimit --as=12884901888 python3 -uB search.py --support 4 --out "$out/result.json" > "$out/search.log" 2>&1
rc=$?
set -e
echo "$rc" > "$out/exit-code.txt"
if [[ "$rc" == 0 ]]; then
  python3 -B - "$out/result.json" <<'PY'
import json,sys
from search import verify
r=json.load(open(sys.argv[1]))
print(r["status"])
if r["status"]=="candidate_contradiction":
    print("Exact replay constant:", verify(3,11,r["terms"]))
PY
fi
exit "$rc"
