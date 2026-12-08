"""Recover exact measures on a rational grid, one per pair of retained blocks."""
import argparse
from fractions import Fraction as Q
import json
from math import isqrt
import subprocess

import numpy as np
from scipy.optimize import linprog
import sympy as sp

from spectral import HERE, cut_types, moment_nodes


def widths(exe,keys):
    lines = ''.join(' '.join(map(str,(k,len(w),*w)))+'\n' for k,w in keys)
    cmd = subprocess.run([exe],text=True,input=lines,capture_output=True,check=True)
    return dict(zip(keys,map(int,cmd.stdout.splitlines()),strict=True))


def add(left,right,scale=1):
    ans = left.copy()
    for j,x in right.items():
        ans[j] = ans.get(j,0)+scale*x
    return {j:x for j,x in ans.items() if x}


def recover(x,rows,ineq,slacks):
    support = [i for i,y in enumerate(x) if y>1e-10]
    active = rows + [row for row,s in zip(ineq,slacks) if abs(s)<1e-9]
    mat = sp.Matrix([[r.get(i,0) for i in support]+[b] for r,b in active])
    R,pivots = mat.rref()
    if len(support) in pivots:
        return None
    w = [Q(float(x[i])).limit_denominator(10**12) for i in support]
    for row,j in reversed(list(enumerate(pivots))):
        w[j] = Q(R[row,-1])-sum(Q(R[row,h])*w[h] for h in range(j+1,len(w)) if R[row,h])
    values = {i:y for i,y in zip(support,w) if y}
    def residual(row,b):
        return sum(v*values.get(i,0) for i,v in row.items())-b
    if min(w)<0 or any(residual(r,b) for r,b in rows) or any(residual(r,b)>0 for r,b in ineq):
        return None
    return values


def fit(pin,exp,den):
    cuts = cut_types()
    atoms = [Q(i,den) for i in range(-den,den+1)]
    n = len(atoms)
    first = {}
    rows,ineq = [],[]
    forms = {}
    for c,cut in enumerate(cuts):
        for r,(k,scale) in enumerate(moment_nodes(*cut)):
            m = {c*n+j:t**r for j,t in enumerate(atoms) if t or not r}
            forms[cut,r] = m
            if not k:
                rows.append((m,scale))
            elif k in pin:
                rows.append((m,scale*pin[k]))
            elif k in first:
                orig,orig_scale = first[k]
                rows.append((add(m,orig,-scale/orig_scale),Q()))
            else:
                first[k] = m,scale
                e = exp[k]
                factor = Q(1,3**(e//2))
                # Inward dyadic approximation is only a search restriction.
                if e%2:
                    factor *= Q(isqrt(2**100//3),2**50)
                for sign in (1,-1):
                    ineq.append(({j:sign*v for j,v in m.items()},scale*factor))
    v = forms[(5,5,1),4]
    eps = forms[(1,5,5),3]
    ineq.extend([({j:-a for j,a in v.items()},-Q(1,6)),(v,Q(1,3)),(add(v,eps,-216),Q(1,6))])
    def dense(cons):
        A = np.zeros((len(cons),len(cuts)*n))
        for h,(row,b) in enumerate(cons):
            for j,a in row.items():
                A[h,j]=float(a)
        return A,[float(b) for row,b in cons]
    A,b = dense(rows)
    U,u = dense(ineq)
    sol = linprog(np.zeros(A.shape[1]),A_ub=U,b_ub=u,A_eq=A,b_eq=b,method='highs-ds',
                  options={'time_limit':30,'primal_feasibility_tolerance':1e-10})
    report = dict(grid_denominator=den,status=sol.message)
    if not sol.success:
        return report,None
    vals = recover(sol.x,rows,ineq,sol.ineqlin.residual)
    if vals is None:
        report['exact']=False
        return report,None
    measures = []
    output = {}
    for c,cut in enumerate(cuts):
        mass = [(t,vals[c*n+j]) for j,t in enumerate(atoms) if c*n+j in vals]
        measures.append([cut,[[str(t),str(w)] for t,w in mass]])
        for r,(k,scale) in enumerate(moment_nodes(*cut)):
            y = sum(w*t**r for t,w in mass)/scale
            assert k not in output or output[k]==y
            output[k] = y
    assert output.pop(())==1 and all(output[k]==v for k,v in pin.items())
    assert all(x*x*3**exp[k]<=1 for k,x in output.items())
    report.update(exact=True,atoms=len(vals))
    return report,dict(measures=measures,assignment=[[k,str(v)] for k,v in sorted(output.items())])


def main():
    p=argparse.ArgumentParser()
    p.add_argument('widths')
    args=p.parse_args()
    audit=json.loads((HERE/'audit.json').read_text())
    prior={(k,tuple(w)):Q(x) for (k,w),x in audit['known_assignment']}
    keys=sorted({k for cut in cut_types() for k,a in moment_nodes(*cut) if k})
    exp=widths(args.widths,keys)
    result=dict(terminal_count=len(keys),originally_known=len(prior),attempts=[])
    # At each stage keep every known coordinate through the specified degree.
    for level in (6,5,4,3,0):
        pins={k:x for k,x in prior.items() if k[0]<=level}
        if result['attempts'] and len(pins)==result['attempts'][-1]['pins']:
            continue
        attempt,solution=fit(pins,exp,48)
        result['attempts'].append(dict(pin_through=level,pins=len(pins),**attempt))
        if solution:
            result.update(solution)
            break
    (HERE/'spectra.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['attempts'],flush=True)


if __name__=='__main__':
    main()
