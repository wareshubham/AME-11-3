"""Check the archived relaxations in the same contraction coordinates."""
from fractions import Fraction as Q
from itertools import islice
import gzip
import json

from bridge import HERE, EXP, apply, transforms
from search import backgrounds, relation
from three_copy_factorized_sdp import factorized_model
from three_copy_ppt_sdp import psd


def incumbent(keys):
    source = EXP / 'three-copy-boundary-swaps/joint.json'
    tail = [(k,tuple(w)) for k,w in json.loads(source.read_text())['new_coordinates']]
    base = set()
    for bg, b in islice(backgrounds(113006), 30000):
        base.update(relation(bg,b))
    base.discard(())
    assert len(base) == 64293
    indices = {k:i for i,k in enumerate(sorted(base)) if k[0]==3}
    indices.update({k:64568+i for i,k in enumerate(tail) if k[0]==3})
    assert set(indices) == set(keys[1:])
    path = EXP / 'joint-single-site-sectors/collective-assignment.json.gz'
    entries = dict(json.loads(gzip.decompress(path.read_bytes())))
    return [Q(1)] + [Q(entries.get(indices[k],0)) for k in keys[1:]]


def equation_check(rows,targets,weights):
    assert all(sum(a*x for a,x in zip(row,weights) if a and x)==b for row,b in zip(rows,targets))


def assess(blocks, weights):
    failures = []
    for name, size, data in blocks:
        triangle = [sum(a*weights[i] for i,a in entry.items()) for entry in data]
        if not psd(triangle, size):
            failures.append(list(name))
    return failures


def main():
    keys, inverse, forward = transforms()
    archived = json.loads((EXP.parent/'certificates/three_copy_factorized_ppt_extension.json').read_text())
    weights = list(map(Q, archived['weights']))
    pin = apply(forward, weights)
    assert pin[0] == 1 and apply(inverse,pin)==weights
    prior = incumbent(keys)
    lifted = apply(inverse,prior)
    _, (rows,targets), blocks = factorized_model()
    for vector in (weights,lifted):
        equation_check(rows,targets,vector)
    assert not assess(blocks,weights)
    failures = assess(blocks,lifted)
    result = dict(equations=len(rows),blocks=len(blocks),moments=[
        [k,str(a),str(b)] for k,a,b in zip(keys[1:],prior[1:],pin[1:])],
        incumbent_non_psd_blocks=failures, archived_ppt_non_psd_blocks=[])
    (HERE/'result.json').write_text(json.dumps(result,indent=2)+'\n')
    print('round trip passed; incumbent failures (original, transpose):',
          [sum(f[0]==side for f in failures) for side in (False,True)], flush=True)


if __name__ == '__main__':
    main()
