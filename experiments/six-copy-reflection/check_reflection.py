"""Direct square and Cauchy–Schwarz tests on the pinned six-copy rows."""
import argparse
import gzip
import json
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from itertools import islice, permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORDER = HERE.parent / 'six-copy-order-bounds'
sys.path.insert(0,str(ORDER))
import check as order
from search import backgrounds, four_qutrit_value, group, reduce_word, relation


def mirrors(executable, keys):
    inputs = [" ".join(map(str,(k,len(word),*word))) for k,word in keys]
    proc = subprocess.run([executable], input="\n".join(inputs)+"\n", text=True,
                          check=True, capture_output=True)
    cuts = [tuple(map(int,line.split())) for line in proc.stdout.splitlines()]
    assert len(cuts) == len(keys)
    return {key:cut for key,cut in zip(keys,cuts) if cut[0]>=0}


def closures(key, cut):
    k, word = key
    f, side = cut
    perms = group(k)[0]
    A = [v for v in range(k) if side>>v & 1]
    D = [v for v in range(k) if v not in A]
    a,b = len(A),len(D)
    partials = []
    L = 0
    for idx in word:
        q = [perms[f].index(v) for v in perms[idx]]
        assert all(q[q[i]]==i and (q[i]==i or (i in A)!=(q[i] in A)) for i in range(k))
        partial = [None if q[i]==i else D.index(q[i]) for i in A]
        partials.append(partial)
        L += sum(q[j]==j for j in D)
    if a>4:
        return []
    original = group(a)[1]
    triples = set()
    for preference in permutations(range(a)):
        closed = []
        for partial in partials:
            unmatched = iter(x for x in preference if x not in partial)
            complete = tuple(next(unmatched) if x is None else x for x in partial)
            closed.append(original[complete])
        terminal,e = reduce_word(a,tuple(sorted(closed)))
        triples.add((terminal,e,L))
    return sorted(triples)


def controls(executable):
    # Balanced two-copy swap with both permutations appearing, plus connected
    # three- and four-copy diagrams sewn from involutions on opposite colors.
    test=[]
    for k, pseq in [(2,[(0,1),(0,1),(1,0),(1,0)]),
                     (3,[(0,1,2),(1,0,2),(2,1,0),(0,1,2)]),
                     (4,[(0,1,2,3),(2,1,0,3),(0,3,2,1),(3,2,1,0)])]:
        test.append((k,tuple(sorted(group(k)[1][p] for p in pseq))))
    for key,cut in mirrors(executable,test).items():
        square = four_qutrit_value(*key)
        assert square > 0
        for t,e,L in closures(key,cut):
            m = four_qutrit_value(*t) if t else 1
            assert m**2 <= square*3**(L+2*e)
    assert len(mirrors(executable,test))==len(test)


def get_problem(exe):
    rows = [row for bg,b in islice(backgrounds(113006),30000) if (row:=relation(bg,b))]
    keys = sorted(set().union(*rows)-{()})
    assert len(keys)==64293 and len(rows)==5940
    cuts = mirrors(exe,keys)
    pairs = {k:closures(k,c) for k,c in cuts.items()}
    return rows,keys,cuts,pairs


def load_assignment(path, keys):
    with gzip.open(path,'rt') as src:
        return {():Fraction(1), **{keys[i]:Fraction(v) for i,v in json.load(src)}}


def audit(values, pairs):
    bad_sign = [k for k in pairs if values.get(k,0)<0]
    failed = []
    for k,reqs in pairs.items():
        for t,e,L in reqs:
            delta = values.get(t,0)**2/Fraction(3**(2*e+L))-values.get(k,0)
            if delta>0:
                failed.append((k,t,e,L,delta))
    return bad_sign,failed


def square_lines(mode):
    positive = [Fraction(1,2**i) for i in range(17)]
    midpoints = [(a+b)/2 for a,b in zip(positive,positive[1:])]
    positive += midpoints
    grid = sorted({Fraction(), *positive, *(-x for x in positive)})
    if mode == "chords":
        return [(a+b, -a*b) for a,b in zip(grid, grid[1:])]
    if mode == "tangents":
        return [(2*a, -a*a) for a in grid]
    return []


def fit(rows, keys, exponents, lower, buffer, pairs, mode):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    index = {k:i for i,k in enumerate(keys)}
    steps = {k:Fraction(1,3**(exponents[k]//2)) for k in keys}
    r,c,d,rhs = [],[],[],[]
    for i,row in enumerate(rows):
        rhs_value = -row.get((),0)
        coeff = {k:a*steps[k] for k,a in row.items() if k}
        scale = max(abs(rhs_value),max(map(abs,coeff.values())))
        rhs.append(float(rhs_value/scale))
        for k,a in coeff.items():
            r.append(i); c.append(index[k]); d.append(float(a/scale))
    bounds=[]
    for k in keys:
        radius = 3**(-0.5*(exponents[k]%2))
        lo = float(lower[k]/steps[k]) + buffer*radius if k in lower else -(1-buffer)*radius
        hi = (1-buffer)*radius
        if lo > hi:
            return None, 'empty buffered interval'
        bounds.append((lo,hi))
    matrix=coo_matrix((d,(r,c)),shape=(len(rows),len(keys))).tocsr()
    sr,sc,sd,br = [],[],[],[]
    lines = square_lines(mode)
    for k,reqs in pairs.items():
        for t,e,L in reqs:
            if not t or t not in steps: continue
            # y_k >= alpha*y_t^2 on the scaled coordinates.
            alpha = steps[t]**2/(steps[k]*3**(L+2*e))
            for slope, intercept in lines:
                coefficient = alpha*slope
                scale = max(1,abs(coefficient))
                row_index = len(br)
                sr.extend([row_index,row_index])
                sc.extend([index[k],index[t]])
                sd.extend([float(-1/scale),float(coefficient/scale)])
                br.append(float((-alpha*intercept-buffer)/scale))
    ub = coo_matrix((sd,(sr,sc)),shape=(len(br),len(keys))).tocsr() if br else None
    res=linprog(np.zeros(len(keys)),A_eq=matrix,b_eq=rhs,A_ub=ub,b_ub=br or None,bounds=bounds,
                method='highs',options={'time_limit':40})
    if not res.success:
        return None,res.message
    basis,_ = order.solve(rows)
    for denominator in (10**9,10**14):
        free={k:steps[k]*Fraction(round(float(x)*denominator),denominator)
              for k,x in zip(keys,res.x) if k not in basis and x}
        values=order.repair(rows,free)
        if (all(v<=1 for v in order.ratios(values,exponents).values()) and
            all(values.get(k,0)>=lo for k,lo in lower.items()) and
            values[()] == 1 and order.residuals(rows,values)==0):
            return values,res.message
    return None,'numerical fit failed exact reconstruction'


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('mirrors')
    parser.add_argument('orders')
    parser.add_argument('--witness',type=Path)
    args=parser.parse_args()
    controls(args.mirrors)
    rows,keys,cuts,pairs=get_problem(args.mirrors)
    keyset=set(keys)
    extra={t for reqs in pairs.values() for t,e,L in reqs if t and t not in keyset}
    allkeys=keyset|extra
    diagrams={k:order.edges(k) for k in allkeys}
    powers=order.order_bounds(args.orders,sorted(set(diagrams.values())))
    exp={k:powers[g] for k,g in diagrams.items()}
    prior=load_assignment(ORDER/'assignment.json.gz',keys)
    bad,failed=audit(prior,pairs)
    necessary={k:max((Fraction(1,3**(L+2*e)) for t,e,L in reqs if not t),default=Fraction())
               for k,reqs in pairs.items()}
    independent_failures=[f for f in failed if not f[1] or f[1] in keyset]
    stronger=[f for f in independent_failures if f[4]>0 and prior.get(f[0],0)>=0]
    result=dict(rows=30000,coordinates=len(keys),square_count=len(cuts),
                square_counts_by_k=dict(Counter(k for k,w in cuts)),
                closure_count=sum(map(len,pairs.values())),outside_coordinates=len(extra),
                constant_lower_bounds=sum(v>0 for v in necessary.values()),
                baseline_negative_squares=len(bad),
                baseline_constant_bound_violations=sum(prior.get(k,0)<v for k,v in necessary.items() if v),
                baseline_failed_closures_on_assigned_inputs=len(independent_failures),
                baseline_failed_closures_despite_nonnegative_diagonal=len(stronger))
    if stronger or independent_failures:
        k,t,e,L,delta=max(stronger or independent_failures,key=lambda f:f[4])
        result['failure_example']=dict(key=k,cut=cuts[k],terminal=t,splice_exponent=e,
                                       identity_pairs=L,value=str(prior.get(k,0)),
                                       terminal_value=str(prior.get(t,0)),gap=str(delta))
    if bad:
        k=min(bad,key=lambda k:prior[k])
        result['negative_example']=dict(key=k,cut=cuts[k],value=str(prior[k]))
    if not bad and not failed:
        result['previous_assignment_passes']=True
    else:
        attempts=[]
        for label,lower,margin in [('chords',necessary,0.0003),('tangents',necessary,0.0003),
                                   ('tangents',necessary,0)]:
            values,status=fit(rows,keys,{k:exp[k] for k in keys},lower,margin,pairs,label)
            attempts.append(dict(model=label,buffer=margin,status=status))
            if values is None: continue
            bs,fs=audit(values,pairs)
            attempts[-1]['failed_squares']=len(bs)
            attempts[-1]['failed_closures']=len(fs)
            if bs or fs: continue
            result['exact_assignment']=True
            if args.witness:
                data=[[i,str(values[k])] for i,k in enumerate(keys) if values.get(k,0)]
                args.witness.write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
            break
        result['attempts']=attempts
    print(json.dumps(result))


if __name__=='__main__':
    main()
