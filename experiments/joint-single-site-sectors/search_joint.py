"""Find one exact assignment for both single-site sectors and the old Grams."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, islice
from pathlib import Path
import argparse
import json
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, vstack

HERE=Path(__file__).resolve().parent
SHARED=HERE.parent/'four-copy-shared-boundary'
sys.path.insert(0,str(SHARED))
import lift
sys.path.insert(0,str(HERE.parent/'six-copy-swap-resolved'))
import audit_swap as twist

split=lift.split


def raw_cases(centers):
    for k,words in centers.items():
        for z in words:
            w=z[1]
            for x,y in combinations(range(k),2):
                side=set(range(2*k))-{x,y}
                d=twist.reflect(k,w,side)
                for site in range(len(w)):
                    h=twist.exchanged(k,w,site,x,y)
                    t=twist.reflect(k,w,side,(site,x,y))
                    yield k,((z,0),h,d,t)


def value(v,diagram):
    k,e=diagram
    return Q(v.get(k,0),3**e)


def sector_audit(cases,v):
    bad=Counter()
    for k,nodes in cases:
        g,h,d,t=[value(v,z) for z in nodes]
        for s in (-1,1):
            if (1+Q(s,3))*(d+s*t)<(g+s*h)**2:
                bad[k,s]+=1
    return dict((str(k),n) for k,n in sorted(bad.items()))


def controls():
    from search import four_qutrit_value,group,reduce_word
    w=(0,1,3,5)
    for x,y in combinations(range(3),2):
        side=set(range(6))-{x,y}
        for j in range(4):
            raw=[reduce_word(3,tuple(sorted(w))),twist.exchanged(3,w,j,x,y),
                 twist.reflect(3,w,side),twist.reflect(3,w,side,(j,x,y))]
            g,h,d,t=[(four_qutrit_value(*key) if key else Q(1))/3**e for key,e in raw]
            assert all((1+Q(s,3))*(d+s*t)>=(g+s*h)**2 for s in (-1,1))


def previous_conditions(cones,exp,legacy_fixed,step):
    facets=split.facets(8,False)
    for (z,a,b),h in cones.items():
        lines=split.simplified(z,a,b,h,legacy_fixed,step,Q())
        if lines is not None:
            yield from lines
            continue
        s=(2*h+exp.get(b,0)-exp.get(a,0)+2)//4
        for nx,ny,t in facets:
            row=Counter()
            row[a]+=(nx-t)*Q(3)**(-s)
            row[b]+=(-nx-t)*Q(3)**(s-h)
            row[z]+=2*ny
            yield row,Q()


def sector_conditions(unique,fixed,step,incumbent):
    for (g,e),(h,f),(d,j),(t,k) in unique:
        for s in (-1,1):
            u,v=Q(1,3**e),Q(s,3**f)
            ratio=1+Q(s,3)
            diagonal=Counter()
            diagonal[d]-=ratio/3**j
            diagonal[t]-=s*ratio/3**k
            if g in fixed and h in fixed:
                yield diagonal,(u*fixed[g]+v*fixed[h])**2
                continue
            center=sum(c*fixed[z] for z,c in ((g,u),(h,v)) if z in fixed)
            radius=sum(abs(c)*step[z] for z,c in ((g,u),(h,v)) if z not in fixed)
            knots={center+radius*i/16 for i in range(-16,17)}
            knots.add(u*incumbent.get(g,0)+v*incumbent.get(h,0))
            pts=sorted(knots)
            for low,high in zip(pts,pts[1:]):
                row=diagonal.copy()
                row[g]+=(low+high)*u
                row[h]+=(low+high)*v
                yield row,-low*high


def solve(mode,rows,cones,signs,order,exp,old,fourier,extra,unique,linear=(),anchor=False,anchor_keys=()):
    nums={k for nodes in unique for k,e in nodes[:2] if k}
    diags={k for nodes in unique for k,e in nodes[2:] if k}
    touched=nums|diags
    steps={k:Q(1,3**(e//2)) for k,e in exp.items()}
    legacy={():Q(1),**{k:x for k,x in extra.items() if k not in touched|fourier}}
    free=(diags if mode=='local' else set(order))-set(legacy)-fourier
    if mode!='secants': free-=nums
    free=sorted(free)
    fixed={k:old.get(k,Q()) for k in set(order)-set(free)}
    fixed[()]=Q(1)
    pos={k:i for i,k in enumerate(free)}
    def conditions():
        yield from previous_conditions(cones,exp,legacy,steps)
        yield from sector_conditions(unique,fixed,steps,old)
        yield from linear
    def matrix(lines,equality):
        rr,cc,dd,bs=[],[],[],[]
        pinned_bad=0
        # Keep one row per generated condition, including constant rows, so
        # exact face recovery can use the unmodified solver residual order.
        for coeff,const in lines:
            terms={}
            for k,a in coeff.items():
                if k in fixed: const+=a*fixed[k]
                elif a: terms[pos[k]]=a*steps[k]
            if not terms and (const!=0 if equality else const>0):
                pinned_bad+=1
            den=max([abs(const),*map(abs,terms.values())]) or 1
            for j,a in terms.items():
                rr.append(len(bs));cc.append(j);dd.append(float(a/den))
            bs.append(float(-const/den))
        return coo_matrix((dd,(rr,cc)),shape=(len(bs),len(free))).tocsr(),bs,pinned_bad
    A,b,be=matrix(((r,Q()) for r in rows),True)
    U,ub,bi=matrix(conditions(),False)
    info=dict(mode=mode,variables=len(free),constant_failures=[be,bi],inequalities=len(ub))
    if be or bi: return None,info
    bounds=[]
    for k in free:
        rad=Q(57735,100000) if exp[k]%2 else Q(1)
        bounds.append((0 if k in signs else -rad,rad))
    near=sorted(set(free)&(nums|set(anchor_keys))) if anchor else []
    if near:
        U=hstack([U,coo_matrix((U.shape[0],len(near)))]).tocsr()
        A=hstack([A,coo_matrix((A.shape[0],len(near)))]).tocsr()
        r,c,v,dist=[],[],[],[]
        for j,k in enumerate(near):
            for sign in (-1,1):
                r.extend([len(dist)]*2);c.extend([pos[k],len(free)+j]);v.extend([sign,-1])
                dist.append(float(sign*old.get(k,0)/steps[k]))
        U=vstack([U,coo_matrix((v,(r,c)),shape=(len(dist),U.shape[1]))]).tocsr()
        ub=ub+dist
    res=linprog(np.r_[np.zeros(len(free)),np.ones(len(near))],A_eq=A,b_eq=b,A_ub=U,b_ub=ub,
                bounds=[(float(lo),float(hi)) for lo,hi in bounds]+[(0,None)]*len(near),method='highs',
                options=dict(time_limit=45,primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10))
    info['status']=res.message
    if not res.success: return None,info
    answer,status=split.recover_faces(rows,free,exp,cones,signs,fixed,steps,conditions,res,bounds)
    info['recovery']=status
    if answer is not None:
        info['negative_sectors']=sector_audit([(n[0][0][0],n) for n in unique],answer)
        if info['negative_sectors']: answer=None
    return answer,info


def main():
    p=argparse.ArgumentParser()
    p.add_argument('mirrors')
    p.add_argument('orders')
    p.add_argument('--output',type=Path,default=HERE/'result.json')
    p.add_argument('--collective',action='store_true')
    p.add_argument('--start', type=Path,
                   help='use a supplied rational joint point as the sector-search reference')
    args=p.parse_args()
    if args.start and args.output.parent.resolve()==HERE:
        p.error('--start requires an output directory separate from the archived sector experiment')
    controls()
    rows,base,cones,signs,order,fourier,exp,extra=lift.problem(args.mirrors,args.orders,json.loads((SHARED/'fit.json').read_text()))
    old=split.ref.load_assignment(SHARED/'assignment.json.gz',order)
    first=split.ref.load_assignment(split.ref.ORDER/'assignment.json.gz',base)
    centers={k:list(islice((z for z in base if z[0]==k and first.get(z,0)),20)) for k in (3,4)}
    cases=list(raw_cases(centers))
    unique=sorted({z for k,z in cases})
    new=sorted({k for z in unique for k,e in z if k}-set(order))
    graphs={k:split.ref.order.edges(k) for k in new}
    scores=split.ref.order.order_bounds(args.orders,sorted(set(graphs.values())))
    exp.update({k:scores[g] for k,g in graphs.items()})
    order=order+new
    report=dict(cases=len(cases),signed_tests=2*len(cases),unique_quadruples=len(unique),
                new_coordinates=len(new),columns=len(order),new_by_order=dict(Counter(k for k,w in new)),
                attempts=[])
    assert len(cases)==1980
    if args.collective:
        if args.output.resolve()==(HERE/'result.json').resolve():
            p.error('--collective requires a separate --output file')
        old=split.ref.load_assignment(HERE/'assignment.json.gz',order)
        import projection
        groups=list(projection.cuts(cases))
    else:
        groups=[]
    if args.start:
        old=split.ref.load_assignment(args.start,order)
    linear=[]
    def add_cuts(v):
        seen=set()
        failed=0
        for _,g,hs,d in groups:
            identity=g,tuple(sorted(hs)),d
            delta=projection.gap(v,g,hs,d)
            if delta>=0: continue
            failed+=1
            if identity in seen: continue
            seen.add(identity)
            a=value(v,g)
            row=Counter({d[0]:-Q(1,3**d[1])})
            row[g[0]]+=2*a/3**g[1]
            offset=-a*a-delta/16
            for h in hs:
                t=value(v,h)-a/3
                row[h[0]]+=Q(9,4)*t/3**h[1]
                row[g[0]]-=Q(3,4)*t/3**g[1]
                offset-=Q(9,8)*t*t
            linear.append((row,offset))
        return failed
    if groups: add_cuts(old)
    modes=['local','all_rows','secants']+(['secants']*9 if groups else [])
    for mode in modes:
        answer,info=solve(mode,rows,cones,signs,order,exp,old,set(fourier),extra,unique,linear,bool(groups))
        report['attempts'].append(info)
        print(info,flush=True)
        if answer is not None and groups:
            info['cuts_before']=len(linear)
            info['failed_collective']=add_cuts(answer)
            if info['failed_collective']:
                answer=None
        if answer is not None:
            assert not sector_audit(cases,answer)
            assert all(answer.get(k,0)==old.get(k,0) for k in fourier)
            lift.save(args.output.with_name('collective-assignment.json.gz' if groups else 'assignment.json.gz'),order,answer)
            report['exact_joint']=True
        args.output.write_text(json.dumps(report,indent=2)+'\n')
        if answer is not None or (mode=='secants' and not info.get('failed_collective') and groups): break


if __name__=='__main__': main()
