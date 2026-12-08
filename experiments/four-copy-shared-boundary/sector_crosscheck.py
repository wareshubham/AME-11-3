"""Apply the concurrently published single-site tests to the new assignment."""
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'handovers/six-copy-contractions'))
sys.path.insert(0,str(HERE.parent/'six-copy-swap-resolved'))
import audit_swap as audit

keys,centers=audit.original_keys_and_centers(HERE.parent/'six-copy-order-bounds/assignment.json.gz')
keys=audit.extended_keys(keys,centers)
old=json.loads((HERE.parent/'three-copy-boundary-swaps/joint.json').read_text())
keys.extend((k,tuple(w)) for k,w in old['new_coordinates'])
corners={(k,tuple(w)) for (k,w),x in json.loads((HERE/'fit.json').read_text())['assignment']}
keys.extend(sorted(corners-set(keys)))
assert len(keys)==64947
v=audit.load_assignment(HERE/'assignment.json.gz',keys)
result=audit.audit(centers,v,set(keys))
print(json.dumps(result,sort_keys=True,indent=2))
