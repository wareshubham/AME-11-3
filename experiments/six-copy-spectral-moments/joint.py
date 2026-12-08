"""Fit the spectral moment bounds and every centered two-site exchange together."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,islice
import gzip
import json
from pathlib import Path
import sys
import sympy as sp

from spectral import HERE, EXP, audit, cut_types, moment_nodes, matrices, signed_minors
from measures import widths
from multiplicity import endpoints
sys.path.insert(0,str(EXP/'joint-single-site-sectors'))
import search_joint as sj


def quadratic(inv,v):
    vec=sp.Matrix(v)
    return Q((vec.T*inv*vec)[0])


def spectral_rows(nodes,values):
    m=[a*values.get(k,0) for k,a in nodes[:5]]
    assert m[0]==1
    (y,cy),(z,cz)=nodes[5:]
    lohi=[]
    for s in (1,-1):
        A=sp.Matrix(2,2,lambda i,j:m[i+j]+s*m[i+j+1])
        assert A.is_positive_definite
        b=[m[i]+s*m[i+1] for i in (2,3)]
        lohi.append(s*(quadratic(A.inv(),b)-m[4]))
    lo,hi=lohi
    assert lo<hi
    yield {y:-cy},lo
    yield {y:cy},-hi
    H=sp.Matrix(3,3,lambda i,j:m[i+j])
    L=sp.Matrix(2,2,lambda i,j:m[i+j]-m[i+j+2])
    assert H.is_positive_definite and L.is_positive_definite
    H,L=H.inv(),L.inv()
    def bounds(t):
        return (quadratic(H,[m[3],m[4],t]),m[4]-quadratic(L,[m[2]-m[4],m[3]-t]))
    grid=[lo+(hi-lo)*j/16 for j in range(17)]
    for a,b in zip(grid,grid[1:]):
        for s,l,r in zip((1,-1),bounds(a),bounds(b)):
            slope=(r-l)/(b-a)
            yield {y:s*slope*cy,z:-s*cz},s*(l-slope*a)


def centered_forms(g, singles, pairs):
    """Linear forms for the centered overlaps, with reciprocal squared norms."""
    def combine(terms):
        coeff=Counter()
        for (k,e),a in terms:
            coeff[k]+=Q(a,3**e)
        return tuple(sorted((k,a) for k,a in coeff.items() if a))
    count=Counter()
    count[combine([(g,1)]),Q(1)]+=1
    for h in singles:
        count[combine([(h,1),(g,-Q(1,3))]),Q(9,8)]+=1
    for (i,j),h in zip(combinations(range(11),2),pairs,strict=True):
        form=combine([(h,1),(singles[i],-Q(1,3)),(singles[j],-Q(1,3)),(g,Q(1,9))])
        count[form,Q(81,64)]+=1
    return [(form,w*n) for (form,w),n in count.items()]


def propose(v,groups,linear,buffer):
    failed=0
    worst=None
    seen=set()
    for d,terms in groups:
        value=sj.value(v,d)
        coeff=Counter({d[0]:-Q(1,3**d[1])})
        offset=0
        for form,w in terms:
            t=sum(a*v.get(k,0) for k,a in form)
            value-=w*t*t
            # Rounded centers keep the search inequalities small.
            approx=Q(round(t*2**60),2**60)
            for k,a in form:
                coeff[k]+=2*w*approx*a
            offset-=w*approx*approx
        worst=value if worst is None else min(worst,value)
        if value<0:
            failed+=1
            padding=max(-value/16,buffer*sj.value(v,d))
            offset+=Q(max(1,round(padding*2**80)),2**80)
            label=tuple(sorted((k,a) for k,a in coeff.items() if a)),offset
            if label not in seen:
                linear.append((coeff,offset))
                seen.add(label)
    return failed,str(worst)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('mirrors')
    p.add_argument('orders')
    p.add_argument('widths')
    p.add_argument('--rounds',type=int,default=8,choices=range(1,9))
    p.add_argument('--baseline',action='store_true',help='repeat the first fit without the dimension corrections')
    p.add_argument('--extra-pins',type=Path,help='fix additional keyed terminal values')
    p.add_argument('--outdir',type=Path,default=HERE)
    args=p.parse_args()
    if args.extra_pins and args.outdir.resolve()==HERE:
        p.error('extra pins require a separate output directory to preserve the archived witness')
    rows,base,cones,signs,order,fourier,exp,extra=sj.lift.problem(
        args.mirrors,args.orders,json.loads((sj.SHARED/'fit.json').read_text()))
    first=sj.split.ref.load_assignment(sj.split.ref.ORDER/'assignment.json.gz',base)
    centers={k:list(islice((z for z in base if z[0]==k and first.get(z,0)),20)) for k in (3,4)}
    cases=list(sj.raw_cases(centers))
    unique=sorted({z for _,z in cases})
    order+=sorted({k for nodes in unique for k,e in nodes if k}-set(order))
    assert len(order)==64990
    old=sj.split.ref.load_assignment(EXP/'three-copy-positivity-bridge/collective-assignment.json.gz',order)
    old[()]=Q(1)
    groups=[]
    touched=set()
    cut_labels=[(key,ab) for k in (3,4) for key in centers[k] for ab in combinations(range(k),2)]
    for n,(key,ab) in zip(range(0,len(cases),11),cut_labels,strict=True):
        block=cases[n:n+11]
        g,_,d,_=block[0][1]
        k,w=g[0]
        assert (k,w)==key
        pairs=[audit.exchanged(k,w,s,*ab) for s in combinations(range(11),2)]
        single=[nodes[1] for _,nodes in block]
        assert single==[audit.exchanged(k,w,(i,),*ab) for i in range(11)]
        groups.append((d,centered_forms(g,single,pairs)))
        touched.update(h for h,e in pairs if h)
    spectra=[moment_nodes(*cut) for cut in cut_types()]
    spectral_keys={k for nodes in spectra for k,a in nodes if k}
    pinned=set(fourier)|{k for k in spectral_keys if k[0]<=4}
    assert pinned<=set(order)
    order+=sorted((spectral_keys|touched)-set(order))
    if args.extra_pins:
        raw=args.extra_pins.read_bytes()
        if args.extra_pins.suffix=='.gz':
            raw=gzip.decompress(raw)
        additions={(k,tuple(w)):Q(v) for (k,w),v in json.loads(raw)['assignment']}
        for k in pinned & additions.keys():
            assert old.get(k,0)==additions[k]
        order+=sorted(additions.keys()-set(order))
        old.update(additions)
        pinned.update(additions)
    exp.update(widths(args.widths,sorted(set(order)-set(exp))))
    extra={k:v for k,v in extra.items() if k not in touched|spectral_keys}
    linear=[line for nodes in spectra for line in spectral_rows(nodes,old)]
    for cut,nodes in zip(cut_types(),spectra):
        lo,reflected=endpoints(cut)
        (k3,a3),(k5,a5)=nodes[3],nodes[5]
        assert lo['cubic']<=a3*old.get(k3,0)<=-reflected['cubic']
        if not args.baseline:
            linear.extend([({k5:-a5},lo['fifth']),({k5:a5},reflected['fifth'])])
    buffer=Q(0) if args.baseline else Q(1,200)
    initial=propose(old,groups,linear,buffer)
    log=dict(initial_complete_pair_failures=initial[0],columns=len(order),
             pair_terminals=len(touched),spectral_terminals=len(spectral_keys),rounds=[])
    outcome=args.outdir/('first-fit.json' if args.baseline else 'joint.json')
    for j in range(args.rounds):
        answer,info=sj.solve('secants',rows,cones,signs,order,exp,old,pinned,extra,unique,
                             linear,True,touched|spectral_keys)
        log['rounds'].append(info)
        if answer is not None:
            before=len(linear)
            bad,gap=propose(answer,groups,linear,buffer)
            spec_bad=sum(len(signed_minors(matrices([a*answer.get(k,0) for k,a in nodes]))[1])
                         for nodes in spectra)
            info.update(failed_pair_projections=bad,minimum_pair_gap=gap,spectral_failures=spec_bad,
                        added_tangents=len(linear)-before)
            if not (bad or spec_bad):
                assert all(answer.get(k,0)==old.get(k,0) for k in pinned)
                name='baseline-assignment.json.gz' if args.baseline else 'assignment.json.gz'
                sj.lift.save(args.outdir/name,order,answer)
                log['exact_joint']=True
        outcome.write_text(json.dumps(log,indent=2)+'\n')
        print(j+1,info.get('status'),info.get('failed_pair_projections'),info.get('spectral_failures'),flush=True)
        if answer is None or log.get('exact_joint'):
            break


if __name__=='__main__':
    main()
