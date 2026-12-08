"""Generate doubled Gram blocks, attempt a common fit and verify it exactly."""
import argparse
import gzip
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import islice
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REFL = HERE.parent / 'six-copy-reflection'
sys.path.insert(0, str(REFL))
import check_reflection as ref
from search import group, reduce_word, four_qutrit_value


@cache
def doubled_site(k, index, mask):
    """Index both sides of the double by the original vertices in this half."""
    labels = [i for i in range(2*k) if mask >> i & 1]
    local = list(range(len(labels)))
    for i, j in enumerate(group(k)[0][index]):
        if i in labels and k+j in labels:
            a, b = labels.index(i), labels.index(k+j)
            local[a], local[b] = b, a
    return group(len(labels))[1][tuple(local)]


def half(key, mask):
    k, word = key
    w = tuple(sorted(doubled_site(k,i,mask) for i in word))
    return reduce_word(mask.bit_count(), w)


def splits(key):
    k = key[0]
    all_vertices = (1 << (2*k))-1
    for mask in range(1, all_vertices, 2):
        if mask.bit_count() <= 6 and 2*k-mask.bit_count() <= 6:
            yield mask, half(key,mask), half(key,all_vertices ^ mask)


def controls():
    tests = [(2,(0,1,1,0)), (3,(0,1,2,4)), (3,(1,2,4,5))]
    for key in tests:
        mid = four_qutrit_value(*key)
        for _, left, right in splits(key):
            diagonal = []
            for t,e in (left,right):
                diagonal.append(F(four_qutrit_value(*t) if t else 1, 3**e))
            assert min(diagonal) >= 0 and diagonal[0]*diagonal[1] >= mid**2


def collect(keys, old, current):
    known = set(keys) | {()}
    centers = [z for k in range(3,7)
               for z in islice((x for x in keys if x[0]==k and old.get(x,0)),20)]
    assert len(centers)==80
    blocks = {}
    counts = Counter()
    first = None
    for z in centers:
        for mask,(a,e),(b,f) in splits(z):
            counts['splits'] += 1
            for diag in (a,b):
                if diag in known:
                    counts['available_diagonals'] += 1
                    counts['old_negative_diagonal'] += old.get(diag,0)<0
                    counts['current_negative_diagonal'] += current.get(diag,0)<0
            if a in known and b in known:
                counts['available_determinants'] += 1
                for name, values in [('old',old),('current',current)]:
                    det = values.get(a,0)*values.get(b,0)/F(3**(e+f))-values.get(z,0)**2
                    counts[name+'_negative_determinant'] += det<0
                    if name=='current' and det<0 and first is None:
                        first = dict(center=z,mask=mask,left=[a,e],right=[b,f],determinant=str(det))
            a,b = sorted((a,b))
            term = z,a,b
            blocks[term] = max(e+f,blocks.get(term,e+f))
    assert (counts['splits'],counts['available_diagonals'],counts['available_determinants'],
            counts['old_negative_diagonal'],counts['old_negative_determinant']) == (
                18960,37068,18160,1402,1411)
    return blocks,counts,first


def full_model(blocks, terms):
    constraints = blocks.copy()
    for k, reqs in terms.items():
        for z,e,L in reqs:
            term = z,(),k
            h = -2*e-L
            constraints[term] = max(h,constraints.get(term,h))
    signs = set(terms) | {v for z,a,b in constraints for v in (a,b)}
    return constraints, signs


def power(e):
    return F(3)**e


def audit(values, signs, constraints):
    bad_sign = sum(values.get(k,0)<0 for k in signs)
    bad_det = sum(values.get(a,0)*values.get(b,0)<values.get(z,0)**2*power(h)
                  for (z,a,b),h in constraints.items())
    return bad_sign,bad_det


def facets(refinement, outer):
    # Rational points in the first octant, reflected to cover the circle.
    pts = set()
    for j in range(refinement+1):
        t = F(j,refinement)
        x,y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        pts.update([(x,y),(-y,x),(-x,-y),(y,-x)])
    import math
    points = sorted(pts,key=lambda point:math.atan2(point[1],point[0]))
    if outer:
        return [(x,y,F(1)) for x,y in points]
    out=[]
    for (x,y),(u,v) in zip(points,points[1:]+points[:1]):
        nx,ny = v-y,x-u
        offset = nx*x+ny*y
        assert offset>0
        out.append((nx,ny,offset))
    return out


def simplified(z, a, b, h, fixed, step, margin):
    """Return sufficient linear rows, or None for a genuine three-variable cone."""
    c = power(h)
    if z == b:
        a,b = b,a
    if z == a:
        coeff = Counter({a:c})
        coeff[b] -= 1
        return [(coeff, F())]
    if a == b:
        root = power(h//2)*(F(1732050807569,10**12) if h%2 else 1)
        return [({z:sign*root, a:-1}, margin*step.get(a,0)) for sign in (-1,1)]
    if b in fixed:
        a,b = b,a
    if a not in fixed:
        return None
    factor = c/fixed[a]
    if z in fixed:
        return [({b:-1},factor*fixed[z]**2 + margin*step.get(b,0))]
    grid = [F(1,2**j) for j in range(23)]
    grid += [(l+r)/2 for l,r in zip(grid,grid[1:])]
    knots = sorted({F(0), *(sign*u*step[z] for u in grid for sign in (-1,1))})
    return [({z:factor*(lo+hi), b:-1}, -factor*lo*hi+margin*step.get(b,0))
            for lo,hi in zip(knots,knots[1:])]


def fit(rows, keys, exp, constraints, signs, extra, refinement, margin, outer=False, reduce=False, faces=False):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    index = {k:i for i,k in enumerate(keys)}
    step = {k:power(-(exp[k]//2)) for k in keys}
    fixed = {():F(1),**extra}

    def form(coeff, constant):
        terms={}
        for k,v in coeff.items():
            if k in fixed:
                constant += v*fixed[k]
            elif v:
                terms[index[k]]=v*step[k]
        scale=max([abs(constant),*map(abs,terms.values())])
        if not scale: return {},0
        return {i:float(v/scale) for i,v in terms.items()},float(-constant/scale)

    def sparse(lines):
        rr,cc,dd,rhs=[],[],[],[]
        for coeff, const in lines:
            terms,target=form(coeff,const)
            i=len(rhs)
            rhs.append(target)
            for j,a in terms.items():
                rr.append(i); cc.append(j); dd.append(a)
        return coo_matrix((dd,(rr,cc)),shape=(len(rhs),len(keys))).tocsr(),rhs

    A,rhs = sparse((row,F()) for row in rows)
    shape = facets(refinement,outer)
    def conditions():
        for (z,a,b),h in constraints.items():
            if reduce:
                lines = simplified(z,a,b,h,fixed,step,margin)
                if lines is not None:
                    yield from lines
                    continue
            # P=3^-s a, Q=3^(s-h) b. The Gram determinant is P Q - z^2.
            s = (2*h+exp.get(b,0)-exp.get(a,0)+2)//4
            pa,pb = power(-s),power(s-h)
            for nx,ny,offset in shape:
                coeff=Counter()
                coeff[a]+=(nx-offset)*pa
                coeff[b]+=(-nx-offset)*pb
                coeff[z]+=2*ny
                # Use a smaller diagonal at unknown coordinates for rounding room.
                shift = margin*((offset-nx)*pa*step.get(a,0)+(offset+nx)*pb*step.get(b,0))
                yield coeff,shift
    U,ub = sparse(conditions())
    bounds=[]
    exact_bounds=[]
    for k in keys:
        if faces:
            radius = F(57735,100000) if exp[k]%2 else F(1)
            lower = 0 if k in signs else -radius
            exact_bounds.append((lower,radius))
            bounds.append((float(lower),float(radius)))
            continue
        radius=3**(-0.5*(exp[k]%2))
        lo=float(margin)*radius if k in signs else -(1-float(margin))*radius
        bounds.append((lo,(1-float(margin))*radius))
    res=linprog(np.zeros(len(keys)),A_ub=U,b_ub=ub,A_eq=A,b_eq=rhs,bounds=bounds,
                method='highs',options={'time_limit':45,**(
                    {'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10}
                    if faces else {})})
    if not res.success: return None,res.message
    if faces:
        return recover_faces(rows, keys, exp, constraints, signs, fixed, step, conditions,
                             res, exact_bounds)
    stats = {}
    pivots,_=ref.order.solve(rows)
    for denominator in (10**10,10**15):
        free={k:step[k]*F(round(float(x)*denominator),denominator)
              for k,x in zip(keys,res.x) if k not in pivots and x}
        values=ref.order.repair(rows,free)
        values.update(extra)
        if reduce:
            stats = dict(failed_radii=sum(v>1 for v in ref.order.ratios(values,exp).values()),
                         failed_signs_and_cones=audit(values,signs,constraints))
        if (values[()]==1 and ref.order.residuals(rows,values)==0 and
            all(v<=1 for v in ref.order.ratios(values,exp).values()) and
            audit(values,signs,constraints)==(0,0)):
            return values,res.message
    return None,('fit did not recover an exact feasible point' if not reduce else stats)


def recover_faces(rows, keys, exp, constraints, signs, fixed, steps, conditions, result, bounds):
    from itertools import chain
    log = []
    # HiGHS returns residuals in the same scaled row order as conditions().
    for tolerance in (1e-9,1e-11,1e-13):
        pinned = dict(fixed)
        for k,x,(lo,hi) in zip(keys,result.x,bounds):
            if abs(x-float(lo))<=tolerance:
                pinned[k] = steps[k]*lo
            elif abs(x-float(hi))<=tolerance:
                pinned[k] = steps[k]*hi
        active_cuts = (line for line,residual in zip(conditions(),result.ineqlin.residual)
                       if abs(residual)<=tolerance)
        reduced = []
        try:
            for coeff,const in chain(((row,F()) for row in rows),active_cuts):
                row = {}
                for k,v in coeff.items():
                    if k in pinned:
                        const += v*pinned[k]
                    elif v:
                        row[k] = F(v)
                if const:
                    row[()] = const
                if row:
                    reduced.append(row)
            pivots,_ = ref.order.solve(reduced)
            free = {k:steps[k]*F(round(float(x)*10**14),10**14)
                    for k,x in zip(keys,result.x) if k not in pinned and k not in pivots and x}
            point = {**ref.order.repair(reduced,free),**pinned}
        except ValueError:
            log.append(dict(tolerance=tolerance,status='inconsistent active set'))
            continue
        assert all(isinstance(v,(int,F)) for v in point.values())
        sign,det = audit(point,signs,constraints)
        radii = sum(v>1 for v in ref.order.ratios(point,exp).values())
        equalities = ref.order.residuals(rows,point)
        log.append(dict(tolerance=tolerance,pinned=len(pinned),reduced_rows=len(reduced),
                        failed_signs=sign,failed_cones=det,failed_radii=radii,failed_rows=equalities))
        if not (sign or det or radii or equalities) and point[()]==1:
            return point,log
    return None,log


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('mirrors')
    parser.add_argument('orders')
    parser.add_argument('--witness',type=Path)
    parser.add_argument('--recovery',action='store_true')
    parser.add_argument('--faces',action='store_true')
    args=parser.parse_args()
    controls()
    rows,keys,cuts,terms=ref.get_problem(args.mirrors)
    old=ref.load_assignment(ref.ORDER/'assignment.json.gz',keys)
    current=ref.load_assignment(REFL/'assignment.json.gz',keys)
    blocks,counts,first=collect(keys,old,current)
    cones,signs=full_model(blocks,terms)
    missing=sorted(signs-set(keys)-{()})
    diagrams={k:ref.order.edges(k) for k in keys+missing}
    scores=ref.order.order_bounds(args.orders,sorted(set(diagrams.values())))
    exponents={k:scores[g] for k,g in diagrams.items()}
    extra={k:power(-(exponents[k]//2))*(F(577350269,10**9) if exponents[k]%2 else 1) for k in missing}
    result=dict(seed=113006,counts=dict(counts),first_failure=first,distinct_split_blocks=len(blocks),
                merged_constraints=len(cones),extra_coordinates=len(missing))
    attempts=[]
    trial={**current,**extra}
    if audit(trial,signs,cones)!=(0,0):
        if args.faces:
            configs = [(8,F(),False)]
        elif args.recovery:
            configs = [(4,F(1,10000),False),(12,F(1,10**6),False),(8,F(),False)]
        else:
            configs = [(4,F(1,10000),False),(12,F(1,10**6),False),(4,F(),True)]
        for refinement,margin,outer in configs:
            trial,status=fit(rows,keys,exponents,cones,signs,extra,refinement,margin,outer,(args.recovery or args.faces),args.faces)
            attempts.append(dict(grid=refinement,margin=str(margin),outer=outer,status=status))
            if trial is not None: break
    result['attempts']=attempts
    if trial is not None:
        assert audit(trial,signs,cones)==(0,0) and ref.order.residuals(rows,trial)==0
        assert all(v<=1 for v in ref.order.ratios(trial,exponents).values())
        result['exact_feasible']=True
        if args.witness:
            coordinate_order=keys+missing
            entries=[[i,str(trial[k])] for i,k in enumerate(coordinate_order) if trial.get(k,0)]
            args.witness.write_bytes(gzip.compress(json.dumps(entries,separators=(',',':')).encode(),mtime=0))
    print(json.dumps(result),flush=True)


if __name__=='__main__':
    main()
