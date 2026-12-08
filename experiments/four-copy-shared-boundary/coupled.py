"""Intersect the earlier sufficient LP with cuts from all joint Fourier blocks."""
from collections import Counter
from fractions import Fraction as Q
import argparse
import json
from pathlib import Path
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix, vstack
from scipy.optimize import linprog
import fit
import lift

split=lift.split


def main():
    p=argparse.ArgumentParser()
    p.add_argument('mirrors')
    p.add_argument('orders')
    p.add_argument('center',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--distance',choices=['max','sum'],default='max')
    p.add_argument('--pin-third', action='store_true',
                   help='impose the exact third moments from the supplied center')
    args=p.parse_args()
    rows,base,cones,signs,order,target,exp,extra=lift.problem(args.mirrors,args.orders,
                                                        json.loads(args.center.read_text()))
    if args.pin_third:
        rows = rows + [{key: Q(1), (): -value} for key,value in target.items() if key[0] == 3]
    keys=list(base)+sorted(set(target)-set(base))
    fixed={():Q(1),**{k:v for k,v in extra.items() if k not in target}}
    step={k:Q(1,3**(exp[k]//2)) for k in keys}
    ix={k:i for i,k in enumerate(keys)}
    n=len(keys)
    deviation_count=1 if args.distance=='max' else len(target)
    variable_count=n+deviation_count
    def sparse(lines):
        r,c,d,targets=[],[],[],[]
        for coeff,constant in lines:
            vals={}
            for k,a in coeff.items():
                if k in fixed: constant+=a*fixed[k]
                elif a: vals[ix[k]]=a*step[k]
            scale=max([abs(constant)]+[abs(v) for v in vals.values()]) or 1
            for j,v in vals.items():
                r.append(len(targets)); c.append(j); d.append(float(v/scale))
            targets.append(float(-constant/scale))
        return coo_matrix((d,(r,c)),shape=(len(targets),variable_count)).tocsr(),np.array(targets)
    shape=split.facets(8,False)
    def old_conditions():
        for (z,a,b),h in cones.items():
            lines=split.simplified(z,a,b,h,fixed,step,Q())
            if lines is not None:
                yield from lines
                continue
            s=(2*h+exp.get(b,0)-exp.get(a,0)+2)//4
            for nx,ny,t in shape:
                row=Counter()
                row[a]+=(nx-t)*Q(3)**(-s)
                row[b]+=(-nx-t)*Q(3)**(s-h)
                row[z]+=2*ny
                yield row,Q()
    bounds=[]
    for k in keys:
        rad=Q(57735,100000) if exp[k]%2 else Q(1)
        bounds.append((0 if k in signs else -rad,rad))
    A,b=sparse((r,Q()) for r in rows)
    U,ub=sparse(old_conditions())
    rr,cc,dd,yy=[],[],[],[]
    for j,(k,x) in enumerate(target.items()):
        for sign in (1,-1):
            rr.extend([len(yy)]*2); cc.extend([ix[k],n+(0 if deviation_count==1 else j)]); dd.extend([sign,-1])
            yy.append(float(sign*x/step[k]))
    D=coo_matrix((dd,(rr,cc)),shape=(len(yy),variable_count)).tocsr()
    U=vstack([U,D]).tocsr(); ub=np.r_[ub,yy]
    model=fit.common.compile_model(fit.common.kernels(fit.common.SIZES))
    masks=fit.representatives(fit.common.SIZES)
    small_keys=sorted(target); si={k:i for i,k in enumerate(small_keys)}
    pencil=[]
    for mask in masks:
        dim=5-mask.bit_count()%2
        G=np.zeros((dim,dim,len(small_keys)+1))
        entries=fit.exact_block(model,mask)
        for (_,coeff),(i,j) in zip(entries,((i,j) for j in range(dim) for i in range(j+1))):
            for k,a in coeff.items():
                if k: G[i,j,si[k]]=float(a*step[k])
                else: G[i,j,-1]=float(a)
            G[j,i]=G[i,j]
        pencil.append(G)
    cutlines=[]
    attempts=[]
    xy=np.array([ix[k] for k in small_keys]); start=monotonic()
    for iteration in range(12):
        W,wb=sparse(cutlines)
        res=linprog(np.r_[np.zeros(n),np.ones(deviation_count)],A_ub=vstack([U,W]).tocsr(),b_ub=np.r_[ub,wb],
                    A_eq=A,b_eq=b,bounds=[(float(a),float(b)) for a,b in bounds]+[(0,None)]*deviation_count,
                    method='highs',options={'time_limit':25,'primal_feasibility_tolerance':1e-10,
                                            'dual_feasibility_tolerance':1e-10})
        record=dict(iteration=iteration+1,status=res.message,cuts=len(cutlines))
        attempts.append(record)
        if not res.success: break
        cur=np.r_[res.x[xy],1.]
        worst=1.
        proposed=[]
        for G in pencil:
            eig,V=np.linalg.eigh(G@cur)
            worst=min(worst,eig[0])
            for j in np.where(eig<0.0001)[0]:
                v=V[:,j]
                lin=np.einsum('i,ijz,j->z',v,G,v)
                # These buffered cuts guide the search only. Final checks use raw PSD.
                proposed.append((float(eig[j]),lin))
        for _,lin in sorted(proposed,key=lambda item:item[0])[:24]:
            row={k:-Q(float(x))/step[k] for k,x in zip(small_keys,lin) if x}
            cutlines.append((row,Q(1,500)-Q(float(lin[-1]))))
        record.update(distance=float(res.fun),worst_eigenvalue=float(worst))
        if worst>=-1e-9:
            # Restore the exact old faces. Coordinates absent from those faces
            # retain the LP values, rounded to rational units.
            import types
            slacks=res.ineqlin.residual[:U.shape[0]-D.shape[0]]
            old_res=types.SimpleNamespace(x=res.x[:n],ineqlin=types.SimpleNamespace(residual=slacks))
            answer,status=split.recover_faces(rows,keys,exp,cones,signs,fixed,step,old_conditions,
                                              old_res,bounds)
            record['recovery']=status
            if answer is not None:
                audit,example=fit.common.assess(fit.common.entry_values(model,answer,set(order)|{()}))
                record['exact_fourier']=audit
                if not audit.get('excluded_masks'):
                    lift.save(args.out.with_suffix('.json.gz'),order,answer)
                    record['exact_joint']=True
                    break
        args.out.write_text(json.dumps(attempts,indent=2)+'\n')
        if monotonic()-start>135: break
    args.out.write_text(json.dumps(attempts,indent=2)+'\n')
    print(attempts[-1])


if __name__=='__main__': main()
