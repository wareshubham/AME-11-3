"""Search for a common moment assignment or an exactly separating PSD dual."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import groupby, product
import json
from math import sqrt
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix, csc_matrix
from importlib.util import module_from_spec, spec_from_file_location

spec=spec_from_file_location("shared_boundary",Path(__file__).with_name("check.py"))
common=module_from_spec(spec)
spec.loader.exec_module(common)

HERE=Path(__file__).resolve().parent


def representatives(sizes):
    patterns=zip(*(common.labels(s) for s in sizes))
    lengths=[len(list(group)) for _,group in groupby(patterns)]
    masks=[]
    for counts in product(*(range(m+1) for m in lengths)):
        start=0
        mask=0
        for n,h in zip(lengths,counts):
            mask+=((1<<h)-1)<<start
            start+=n
        masks.append(mask)
    return masks


def exact_block(model,m):
    # Upper triangle, column major, matching the solver's svec convention.
    keep=list(range(1 if m.bit_count()%2 else 0,5))
    out=[]
    for j in keep:
        for i in keep:
            if i>j: break
            symbols,A=model[i,j]
            coeff=Counter()
            scale=243**((i!=0)+(j!=0))
            for index in np.flatnonzero(A[m]):
                k,e=symbols[index]
                coeff[k]+=Q(int(A[m,index])*scale,3**e)
            out.append((i==j,{k:a for k,a in coeff.items() if a}))
    return out


def solve(model,keys,exp,pin,solver,side=None):
    import clarabel
    free=[k for k in keys if k not in pin]
    ix={k:i for i,k in enumerate(free)}
    steps={k:Q(1,3**(exp[k]//2)) for k in free}
    fixed={():Q(1),**pin}
    # Cache one column of each linear form at each representative.
    masks=representatives(common.SIZES)
    rr,cc,dd,targets,cones=[],[],[],[],[]
    for m in masks:
        d=4 if m.bit_count()%2 else 5
        cones.append(clarabel.PSDTriangleConeT(d))
        for diag,coeff in exact_block(model,m):
            scale=1. if diag else sqrt(2.)
            row=len(targets)
            constant=Q()
            for k,x in coeff.items():
                if k in fixed:
                    constant+=x*fixed[k]
                else:
                    rr.append(row); cc.append(ix[k]); dd.append(float(-x*steps[k])*scale)
            if diag:
                rr.append(row); cc.append(len(free)); dd.append(1.)
            targets.append(float(constant)*scale)
    weights=[]
    for rows,ctype in zip(side or ([],[]),(clarabel.ZeroConeT,clarabel.NonnegativeConeT)):
        if rows:
            cones.append(ctype(len(rows)))
        for coeff in rows:
            const=sum(a*fixed[k] for k,a in coeff.items() if k in fixed)
            norm=max([abs(const)]+[abs(a*steps[k]) for k,a in coeff.items() if k not in fixed])
            if not norm: norm=Q(1)
            weights.append(norm)
            for k,a in coeff.items():
                if k not in fixed:
                    rr.append(len(targets)); cc.append(ix[k]); dd.append(float(-a*steps[k]/norm))
            targets.append(float(const/norm))
    for i,k in enumerate(free):
        for sign in (-1,1):
            rr.append(len(targets)); cc.append(i); dd.append(sign)
            targets.append(3.**(-0.5*(exp[k]%2)))
    cones.append(clarabel.NonnegativeConeT(2*len(free)))
    A=coo_matrix((dd,(rr,cc)),shape=(len(targets),len(free)+1)).tocsc()
    obj=np.zeros(A.shape[1]); obj[-1]=-1
    if solver=='clarabel':
        st=clarabel.DefaultSettings()
        st.verbose=False; st.max_threads=1; st.time_limit=70; st.max_iter=100
        st.chordal_decomposition_enable=False
        sol=clarabel.DefaultSolver(csc_matrix((len(obj),len(obj))),obj,A,np.array(targets),cones,st).solve()
        x,z=sol.x,sol.z
        status=str(sol.status)
    else:
        assert side is None
        import scs
        # SCS orders the lower triangle by columns. Reorder within each PSD block.
        idx=[]; start=0
        for m in masks:
            d=4 if m.bit_count()%2 else 5
            for i in range(d):
                for j in range(i,d):
                    idx.append(start+j*(j+1)//2+i)
            start+=d*(d+1)//2
        order=list(range(start,len(targets)))+idx
        sol=scs.solve(dict(A=A[order,:].tocsc(),b=np.array(targets)[order],c=obj),
                      dict(l=2*len(free),s=[4 if m.bit_count()%2 else 5 for m in masks]),
                      verbose=False,time_limit_secs=70,max_iters=12000,eps_abs=1e-7,eps_rel=1e-7)
        x=sol['x']; z=np.zeros(len(order)); z[order]=sol['y']
        status=sol['info']['status']
    info=dict(status=status,margin=float(x[-1]),columns=len(free),frequency_classes=len(masks))
    if x[-1]>=-1e-6:
        for den in (10**8,10**12):
            values={**fixed,**{k:steps[k]*Q(round(x[i]*den),den) for k,i in ix.items()}}
            ok,example=common.assess(common.entry_values(model,values,set(keys)|{()}))
            norm_bad=sum(values[k]**2*3**exp[k]>1 for k in keys)
            info.update(checks=ok,radius_failures=norm_bad)
            if not ok.get('excluded_masks') and not norm_bad:
                return info,values,None
    else:
        cert=dual(model,masks,z,exp,fixed,side,weights)
        info['exact_separation_bound']=cert[0]
        if Q(cert[0])<0:
            return info,None,cert
    return info,None,None


def dual(model,masks,mult,exp,fixed,side,weights):
    form=Counter()
    start=0
    factors=[]
    denominator=10**10
    for m in masks:
        block=exact_block(model,m)
        d=4 if m.bit_count()%2 else 5
        M=np.zeros((d,d))
        index=[(i,j) for j in range(d) for i in range(j+1)]
        for n,(i,j) in enumerate(index):
            M[i,j]=M[j,i]=mult[start+n]/(1 if i==j else sqrt(2.))
        start+=len(index)
        vals,U=np.linalg.eigh(M)
        R=np.rint((U*np.sqrt(np.maximum(0,vals)))*denominator).astype(np.int64)
        W=R.astype(object)@R.astype(object).T
        factors.append([m,R.tolist()])
        for (i,j),(diag,coeff) in zip(index,block):
            a=int(W[i,j])*(1 if diag else 2)
            for k,c in coeff.items():
                form[k]+=a*c
    linear=[]
    if side:
        for j,coeff in enumerate(side[0]+side[1]):
            y=Q(round(mult[start+j]*denominator),denominator)
            if j>=len(side[0]): y=max(Q(),y)
            y/=weights[j]
            if y:
                linear.append((j,str(y)))
                for k,c in coeff.items():
                    form[k]+=denominator**2*y*c
    upper=Q()
    for k,c in form.items():
        if k in fixed:
            upper+=c*fixed[k]
        else:
            radius=Q(1,3**(exp[k]//2))*(Q(577350270,10**9) if exp[k]%2 else 1)
            upper+=abs(c)*radius
    return (str(upper/denominator**2),factors,linear) if side else (str(upper/denominator**2),factors)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('orders')
    parser.add_argument('output',type=Path)
    parser.add_argument('--solver',default='clarabel',choices=['clarabel','scs'])
    args=parser.parse_args()
    model=common.compile_model(common.kernels(common.SIZES))
    keys=sorted({z for symbols,A in model.values() for z,e in symbols if z})
    order=common.bd.split.ref.order
    graphs={k:order.edges(k) for k in keys}
    scores=order.order_bounds(args.orders,sorted(set(graphs.values())))
    exp={k:scores[g] for k,g in graphs.items()}
    attempts=[]
    for pin in [{k:Q(1,3**11) for k in keys if k[0]==3},{}]:
        info,values,cert=solve(model,keys,exp,pin,args.solver)
        info['pinned_third']=bool(pin)
        attempts.append(info)
        out=dict(attempts=attempts)
        if values:
            out['assignment']=[[k,str(values[k])] for k in keys]
        if cert:
            name='fixed-dual.json' if pin else 'unrestricted-dual.json'
            (args.output.parent/name).write_text(json.dumps(cert)+'\n')
            out['dual_file']=name
        args.output.write_text(json.dumps(out,indent=2)+'\n')
        print(info,flush=True)
        if values or (cert and not pin): break


if __name__=='__main__':
    main()
