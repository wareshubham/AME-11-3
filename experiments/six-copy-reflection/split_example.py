"""Check the single explicit split in proofs/six-copy-reflection-gram.md."""
import json
from itertools import islice
from pathlib import Path
from verify import backgrounds, canonical, load, relation

root=Path(__file__).resolve().parent
keys=sorted(set().union(*(relation(bg,b) for bg,b in islice(backgrounds(113006),30000)))-{()})
middle=canonical(3, ((0,1,2),)*5+((1,2,0),)*5+((2,0,1),))
diagonal=canonical(5, ((3,4,2,0,1),)*5+((4,2,1,3,0),)*5+((2,3,0,1,4),))
assert diagonal==(5,(0,0,0,0,0,33,33,33,33,33,52))
assert middle in keys and diagonal in keys
result={}
for label,path in [('previous',root.parent/'six-copy-order-bounds/assignment.json.gz'),
                   ('current',root/'assignment.json.gz')]:
    v=load(path,keys)
    m=v.get(middle,0)
    d=v.get(diagonal,0)
    result[label]=dict(off_diagonal=str(m),second_diagonal=str(d),determinant=str(d-m*m))
print(json.dumps(result))
