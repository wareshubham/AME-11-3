"""Project necessary earlier conditions onto the shared Fourier coordinates."""
import argparse
from collections import Counter
from fractions import Fraction as Q
import json
from pathlib import Path
import fit
import lift


def linear_model(rows,cones,signs,exp,keep):
    radius={k:Q(1,3**(e//2))*(Q(577350270,10**9) if e%2 else 1) for k,e in exp.items()}
    eq,ineq={},{}
    def span(k,c):
        if k==(): return (c,c)
        v=abs(c)*radius[k]
        if k not in signs: return (-v,v)
        return (0,v) if c>0 else (-v,0)
    def add(row,equality=False):
        row={k:Q(c) for k,c in row.items() if c}
        if not row: return
        if not equality and sum(span(k,c)[0] if k!=() and k not in signs else
                     (c if not k else -abs(c)*radius[k]) for k,c in row.items())>=0:
            return
        first=min(row)
        scale=row[first] if equality else abs(row[first])
        canon=tuple(sorted((k,c/scale) for k,c in row.items()))
        (eq if equality else ineq)[canon]=dict(canon)
    def project(row,equality=False):
        inside={k:c for k,c in row.items() if k in keep or not k}
        if not inside: return
        lo=hi=Q()
        for k,c in row.items():
            if k and k not in keep:
                l,r=span(k,c)
                lo+=l; hi+=r
        if equality and lo==hi:
            inside[()]=inside.get((),0)+lo
            add(inside,True)
        else:
            upper=inside.copy()
            upper[()]=upper.get((),0)+hi
            add(upper)
            if equality:
                lower={k:-c for k,c in inside.items()}
                lower[()]=lower.get((),0)-lo
                add(lower)
    for row in rows: project(row,True)
    for k in sorted(signs&keep): add({k:1})
    for (z,a,b),h in cones.items():
        if not ({z,a,b}&keep): continue
        # Each direction (p,q) gives p^2*P + 2*p*q*z + q^2*R >= 0, P R=a*b*3^-h.
        s=(2*h+exp.get(b,0)-exp.get(a,0)+2)//4
        for j in range(-6,7):
            for sign in (-1,1):
                r=sign*Q(2)**j
                row=Counter()
                row[a]+=Q(3)**(-s)
                row[z]+=2*r
                row[b]+=r*r*Q(3)**(s-h)
                project(row)
    return list(eq.values()),list(ineq.values())


def main():
    p=argparse.ArgumentParser()
    p.add_argument('mirrors')
    p.add_argument('orders')
    p.add_argument('fit',type=Path)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    rows,keys,cones,signs,order,targets,exp,extra=lift.problem(args.mirrors,args.orders,json.loads(args.fit.read_text()))
    keep=sorted(targets)
    side=linear_model(rows,cones,signs,exp,set(keep))
    model=fit.common.compile_model(fit.common.kernels(fit.common.SIZES))
    info,values,cert=fit.solve(model,keep,exp,{},'clarabel',side)
    out=dict(equality_rows=len(side[0]),inequality_rows=len(side[1]),status=info)
    if values:
        out['assignment']=[[k,str(values[k])] for k in keep]
        out['exact_equality_failures']=sum(sum(c*values[k] for k,c in row.items())!=0 for row in side[0])
        out['exact_inequality_failures']=sum(sum(c*values[k] for k,c in row.items())<0 for row in side[1])
    if cert:
        (args.output.parent/'projected-dual.json').write_text(json.dumps(cert)+'\n')
        out['dual_file']='projected-dual.json'
    print({k:v for k,v in out.items() if k!='assignment'},flush=True)
    args.output.write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__': main()
