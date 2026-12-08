"""Exact scalar spectral tests on the archived joint contraction assignment."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import sys

import sympy as sp

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
sys.path[:0] = [str(EXP / 'two-site-centered-boundary'), str(EXP / 'six-copy-swap-resolved'),
                str(EXP.parent / 'handovers/six-copy-contractions')]
import audit
import audit_swap
from search import group, reduce_word


def cut_types():
    cuts = set()
    for a,b,c in combinations_with_replacement(range(1,6),3):
        if a+b+c==11:
            cuts.update([(a,b,c),(a,c,b),(b,c,a)])
    return sorted(cuts)


def gates(k):
    ident = tuple(range(k))
    return ident, ident[1:]+ident[:1], ident[-1:]+ident[:-1]


def moment_nodes(a,b,c):
    result = [((),Q(1))]
    for r in range(1,7):
        identity, cycle, inverse = gates(r)
        ix = group(r)[1]
        word = tuple(sorted([ix[identity]]*c + [ix[cycle]]*a + [ix[inverse]]*b))
        key, e = reduce_word(r,word)
        result.append((key,Q(3)**(r*max(a,b)-a-b-e)))
    return result


def matrices(moments):
    def difference(a,b):
        return None if a is None or b is None else a-b
    def shifted(i,j,sign):
        x,y=moments[i+j:i+j+2]
        return None if x is None or y is None else x+sign*y
    return (
        [[moments[i+j] for j in range(4)] for i in range(4)],
        [[difference(moments[i+j],moments[i+j+2]) for j in range(3)] for i in range(3)],
        *([[shifted(i,j,sign) for j in range(3)] for i in range(3)] for sign in (1,-1)),
    )


def evaluate(nodes, values):
    return [coef*values[k] if k in values else None for k,coef in nodes]


def signed_minors(matrices):
    tests = 0
    bad = []
    for kind,M in zip(('hankel','interval','plus','minus'),matrices,strict=True):
        for d in range(1,len(M)+1):
            for ix in combinations(range(len(M)),d):
                block = [[M[i][j] for j in ix] for i in ix]
                if any(x is None for row in block for x in row):
                    continue
                det = sp.Matrix(block).det()
                tests += 1
                if det<0:
                    bad.append([kind,ix,str(det)])
    return tests,bad


def main():
    keys,_ = audit.ordering(EXP,audit_swap)
    path = EXP/'three-copy-positivity-bridge/collective-assignment.json.gz'
    values = audit_swap.load_assignment(path,keys)
    known = set(keys)
    data = {}
    rows = []
    for cut in cut_types():
        nodes = moment_nodes(*cut)
        for key,_ in nodes:
            if key and key in known:
                data[key] = values.get(key,Q())
        vals = evaluate(nodes,{():Q(1),**data})
        assert vals[:3]==[1,Q(1,3**cut[0]),Q(3)**(2*cut[1]-11)]
        checked, negatives = signed_minors(matrices(vals))
        rows.append(dict(cut=cut,moments=[None if v is None else str(v) for v in vals],
                         known_minors=checked,negative_minors=negatives))
    out = dict(cuts=rows,known_assignment=[[k,str(v)] for k,v in sorted(data.items())])
    (HERE/'audit.json').write_text(json.dumps(out,indent=2)+'\n')
    print([(r['cut'],[i for i,v in enumerate(r['moments']) if v is not None],len(r['negative_minors'])) for r in rows])


if __name__=='__main__':
    main()
