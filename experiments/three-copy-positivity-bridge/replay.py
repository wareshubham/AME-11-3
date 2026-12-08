"""Replay the signed-projector obstructions and the joint rational witness."""
import argparse
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations
import json
from math import comb, factorial, prod
from pathlib import Path
import subprocess
import sys

from bridge import HERE, EXP, apply, transforms
from three_copy_factorized_sdp import factorized_model
from sympy import Matrix
from importlib.util import module_from_spec, spec_from_file_location

FOUR = EXP/'four-copy-shared-boundary/replay.py'
spec = spec_from_file_location('four_replay', FOUR)
four = module_from_spec(spec)
spec.loader.exec_module(four)


def probabilities(values):
    """Local T/A projector event on each site, averaged over alternating-site choices."""
    perms = list(permutations(range(3)))
    odd = [sum(x>y for i,x in enumerate(p) for y in p[i+1:])%2 for p in perms]
    by_odd = [Q()]*12
    for word in combinations_with_replacement(range(6),11):
        k,e = four.contract(tuple(perms[i] for i in word))
        count = factorial(11)//prod(factorial(word.count(i)) for i in range(6))
        by_odd[sum(odd[i] for i in word)] += values[k]*Q(count,3**e)
    result = []
    for a in range(12):
        total = Q()
        for l, val in enumerate(by_odd):
            weight = sum((-1)**j*comb(l,j)*comb(11-l,a-j)
                         for j in range(max(0,a+l-11),min(l,a)+1))
            total += weight*val
        result.append(total/(6**11*comb(11,a)))
    assert all(v==0 for v in result[1::2])
    return result


def minors(setup,weights):
    _, (rows,targets), blocks = setup
    assert all(sum(a*x for a,x in zip(row,weights) if a and x)==b for row,b in zip(rows,targets))
    count = 0
    bad = []
    for name,size,data in blocks:
        triangle = [sum(c*weights[i] for i,c in row.items()) for row in data]
        table = Matrix(size,size,lambda i,j:triangle[max(i,j)*(max(i,j)+1)//2+min(i,j)])
        failed = False
        for n in range(1,size+1):
            for ix in combinations(range(size),n):
                failed |= bool(table.extract(ix,ix).det() < 0)
                count += 1
        if failed:
            bad.append(list(name))
    return count, bad


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('widths')
    p.add_argument('--boundary',type=Path,default=HERE/'boundary.json')
    args = p.parse_args()
    result = json.loads((HERE/'result.json').read_text())
    old, new = ({():Q(1)}, {():Q(1)})
    for (k,w),v,x in result['moments']:
        old[k,tuple(w)], new[k,tuple(w)] = Q(v), Q(x)
    assignment = {(k,tuple(w)):Q(x) for (k,w),x in json.loads(args.boundary.read_text())['assignment']}
    assert {k:v for k,v in assignment.items() if k[0]==3} == {k:v for k,v in new.items() if k}

    keys, inverse, _ = transforms()
    setup = factorized_model()
    archive = json.loads((EXP.parent/'certificates/three_copy_factorized_ppt_extension.json').read_text())
    reports = []
    for values,failures in ((old,result['incumbent_non_psd_blocks']), (new,[])):
        weights = apply(inverse,[values[k] for k in keys])
        counts,bad = minors(setup,weights)
        assert bad==failures
        if values is new:
            assert weights==list(map(Q,archive['weights']))
        prob = probabilities(values)
        for i,(t,a,p,q,r,s) in enumerate(setup[0]):
            if t+a == 11:
                assert weights[i]==4*comb(11,a)*prob[a]
        reports.append(dict(minors=counts,negative_blocks=[sum(z[0]==b for z in bad) for b in (False,True)],
                            projector_probabilities=list(map(str,prob))))
    run = subprocess.run([sys.executable,'-B',str(FOUR),args.widths,'--moments',str(args.boundary)],
                         capture_output=True,text=True,check=True)
    print(json.dumps(dict(three_copy=reports,four_copy=json.loads(run.stdout)),indent=2))


if __name__=='__main__':
    main()
