#!/usr/bin/env bash
# Standalone cross-check using the existing formal/ pin. Imports only Mathlib.
set -euo pipefail
cd "$(dirname "$0")/../formal"
export LC_ALL=C.UTF-8
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
src=../lean/AME113Results
lake env lean --version
for mod in CubicEndpointSpectrum PredictionPackingBounds ErasureBounds; do
  cp "$src/$mod.lean" "$d/$mod.lean"
  echo >> "$d/$mod.lean"
  grep "^#print axioms AME113Results\.$mod\." "$src/Axioms.lean" >> "$d/$mod.lean"
  lake env lean -j2 -DwarningAsError=true "$d/$mod.lean" | tee "$d/$mod.log"
done
cp AME/BalancedContractions.lean "$d/"
lake env lean -j2 -DwarningAsError=true "$d/BalancedContractions.lean" | tee "$d/BalancedContractions.log"
python3 ../lean/scan_forbidden.py "$d"
python3 - "$d" <<'PY'
import re,sys,pathlib
root=pathlib.Path(sys.argv[1])
count=0
for src in sorted(root.glob('*.lean')):
    names=re.findall(r'^#print axioms (\S+)',src.read_text(),re.M)
    ns='AME.' if src.stem=='BalancedContractions' else 'AME113Results.'
    public=[ns+src.stem+'.'+n for n in re.findall(r'^theorem (\w+)',src.read_text(),re.M)]
    rows=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]",src.with_suffix('.log').read_text(),re.M)
    if names!=public or [n for n,_ in rows]!=names:
        sys.exit('incomplete declaration audit: '+src.name)
    for name,ax in rows:
        if set(re.split(r',\s*',ax))-{'propext','Classical.choice','Quot.sound'}:
            sys.exit('unexpected dependency: '+name)
    count+=len(rows)
print('Checked', count, 'public declarations.')
PY
