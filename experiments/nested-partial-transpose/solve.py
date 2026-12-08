"""Bounded semidefinite search with exact checking of rational proposals."""
import argparse
from fractions import Fraction as Q
import json
from math import sqrt
import numpy as np
import scipy.sparse as sparse
from sympy import Matrix
import clarabel

from nested import HERE, SOURCE, assess, at, cut_types, model, node
from measures import widths
from multiplicity import endpoints


def other_constraints():
    blocks=[]
    for cut in cut_types():
        def scalar(i):
            k,a=node(cut,0,i,0)
            return k,a
        def append(name,basis,terms):
            data=[]
            for j,n in enumerate(basis):
                for m in basis[:j+1]:
                    row={}
                    for r,w in terms(m+n):
                        k,a=scalar(r)
                        row[k]=row.get(k,0)+w*a
                    data.append(row)
            blocks.append(((cut,-1,name),len(basis),data))
        append('six-H',list(range(4)),lambda i:[(i,1)])
        append('six-I',list(range(3)),lambda i:[(i,1),(i+2,-1)])
        for sign in (-1,1):
            append('six-linear'+str(sign),list(range(3)),lambda i:[(i,1),(i+1,sign)])
        lo,hi=endpoints(cut)
        for r,title in ((3,'cubic'),(5,'fifth')):
            k,a=scalar(r)
            for sign,v in ((1,lo[title]),(-1,hi[title])):
                blocks.append(((cut,-1,title+str(sign)),1,[{k:sign*a,():-v}]))
    return blocks


def coeffs(block,fixed,scale):
    label,d,forms=block
    keys=sorted({k for f in forms for k in f if k not in fixed})
    mats=[[] for _ in range(len(keys)+1)]
    for row in forms:
        mats[0].append(sum(a*fixed[k] for k,a in row.items() if k in fixed))
        for j,k in enumerate(keys):
            mats[j+1].append(row.get(k,0)*scale[k])
    # One coordinate complement of the universal kernel suffices by congruence.
    stack=[[at(M,i,j) for j in range(d)] for M in mats for i in range(d)]
    stack=[v for v in stack if any(v)]
    if not stack:
        return None
    numeric=np.array(stack,float)
    norms=np.max(np.abs(numeric),axis=1)
    if np.linalg.matrix_rank(numeric/norms[:,None])==d:
        keep=range(d)
    else:
        keep=Matrix(stack).rref()[1]
    size=len(keep)
    cols=[j*(j+1)//2+i for n,j in enumerate(keep) for i in keep[:n+1]]
    # Positive diagonal congruence and a scalar rescaling for the proposal only.
    numeric=np.array(mats,float)[:,cols].T
    diag=[j*(j+3)//2 for j in range(size)]
    norms=np.max(np.abs(numeric[diag]),axis=1)
    norms[norms==0]=1
    factors=[(1 if i==j else sqrt(2))/sqrt(norms[i]*norms[j])
             for j in range(size) for i in range(j+1)]
    return keys,numeric*np.array(factors)[:,None],size,diag


def search(blocks,keys,exp,pin):
    fixed={():Q(1),**pin}
    free=[k for k in keys if k not in fixed]
    pos={k:i for i,k in enumerate(free)}
    step={k:Q(1,3**(exp[k]//2)) for k in free}
    R,C,V,b,cones=[],[],[],[],[]
    for block in blocks:
        unused,size,data=block
        if all(row.keys()<=fixed.keys() for row in data):
            continue
        built=coeffs(block,fixed,step)
        if built is None:
            continue
        active,A,size,diag=built
        start=len(b)
        b.extend(A[:,0])
        rr,cc=np.nonzero(A[:,1:])
        R.extend(start+rr); C.extend(pos[active[j]] for j in cc); V.extend(-A[rr,cc+1])
        for j in diag:
            R.append(start+j); C.append(len(free)); V.append(1.)
        cones.append(clarabel.PSDTriangleConeT(size))
    for k in free:
        for sign in (-1,1):
            R.append(len(b)); C.append(pos[k]); V.append(sign)
            b.append(3**(-0.5*(exp[k]%2)))
    cones.append(clarabel.NonnegativeConeT(2*len(free)))
    R.append(len(b)); C.append(len(free)); V.append(1.); b.append(1.)
    cones.append(clarabel.NonnegativeConeT(1))
    n=len(free)+1
    A=sparse.coo_matrix((V,(R,C)),shape=(len(b),n)).tocsc()
    objective=np.zeros(n); objective[-1]=-1.
    st=clarabel.DefaultSettings()
    st.max_threads=1; st.time_limit=45; st.max_iter=130; st.verbose=False
    st.chordal_decomposition_enable=False
    sol=clarabel.DefaultSolver(sparse.csc_matrix((n,n)),objective,A,np.array(b),cones,st).solve()
    report=dict(status=str(sol.status),margin=sol.x[-1],free=len(free))
    if sol.x[-1]>=-1e-7 and str(sol.status) in ('Solved','AlmostSolved'):
        for den in (10**9,10**13,10**16):
            x={**fixed,**{k:step[k]*Q(round(den*sol.x[i]),den) for i,k in enumerate(free)}}
            check=assess(blocks,x)
            report['negative_blocks']=len(check['failures'])
            report['radius_failures']=sum(x[k]**2*3**exp[k]>1 for k in keys)
            if not check['failures'] and not report['radius_failures']:
                return report,x
    return report,None


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('widths')
    args=parser.parse_args()
    blocks=model()+other_constraints()
    keys=sorted({k for _,d,forms in blocks for f in forms for k in f if k})
    exp=widths(args.widths,keys)
    prior={(k,tuple(w)):Q(v) for (k,w),v in json.loads((HERE/'audit.json').read_text())['prior']}
    spec={node(c,0,i,0)[0] for c in cut_types() for i in range(3,7)}
    fourier={(k,tuple(w)) for (k,w),v in json.loads((SOURCE.parent/'three-copy-positivity-bridge/boundary.json').read_text())['assignment']}
    out=dict(attempts=[])
    for name,keep in [('incumbent',set(prior)),('spectra_and_fourier',spec|fourier),
                      ('fourth_and_fourier',{k for k in spec if k and k[0]<=4}|fourier),
                      ('third',{k for k in prior if k[0]==3}),('free',set())]:
        pin={k:prior[k] for k in keep if k in prior}
        fin=assess(blocks,{():Q(1),**pin})
        if fin['failures']:
            result=dict(exact_pinned_failure=fin['failures'][0]); x=None
        else:
            result,x=search(blocks,keys,exp,pin)
        out['attempts'].append(dict(section=name,pins=len(pin),**result))
        if x:
            out['assignment']=[[k,str(x[k])] for k in keys]
        (HERE/'fit.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
        print(name,result,flush=True)
        if x: break


if __name__=='__main__':
    main()
