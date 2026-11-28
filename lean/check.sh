#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

lake --wfail build
python3 scan_forbidden.py AME113
python3 scan_forbidden.py AME113Results

audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean AME113/Axioms.lean | tee "$audit"
lake env lean AME113Results/Axioms.lean | tee -a "$audit"

python3 - "$audit" AME113/Axioms.lean AME113Results/Axioms.lean <<'PY'
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
output = Path(sys.argv[1]).read_text()
checks = re.findall(r"^'[^']+' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output, re.M)
expected = sum(Path(f).read_text().count("#print axioms ") for f in sys.argv[2:])
if len(checks) != expected:
    raise SystemExit(f"Expected {expected} axiom checks, received {len(checks)}.")
unexpected = {axiom.strip() for entry in checks for axiom in entry.split(",") if axiom.strip()} - allowed
if unexpected:
    raise SystemExit(f"Unexpected axioms: {', '.join(sorted(unexpected))}")
print(f"Verified axiom lists for {expected} declarations.")
PY
