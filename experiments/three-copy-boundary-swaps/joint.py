"""Recover shared three-copy values and test them against the pinned six-copy rows."""
import argparse
from fractions import Fraction as Q
import gzip
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import numpy as np

HERE=Path(__file__).resolve().parent
spec=spec_from_file_location('boundary',HERE/'check.py')
boundary=module_from_spec(spec)
spec.loader.exec_module(boundary)
split=boundary.split


def matrices():
    blocks=[]
    for sizes in boundary.partitions(11):
        if max(sizes)>5:
            continue
        prof=boundary.profiles(sizes)
        nodes=[boundary.reduce_word(3,tuple(sorted(boundary.wires(sizes,s)))) for s in prof]
        G=[[boundary.kernel(sizes,s,t) for t in prof] for s in prof]
        blocks.append((sizes,nodes,G))
    return blocks


def gaps(blocks,values):
    return [boundary.schur(G,range(len(nodes)),{i:values[z]/3**e for i,(z,e) in enumerate(nodes)},
                           boundary.norm(sizes)) for sizes,nodes,G in blocks]


def targets(blocks):
    keys=sorted({z for sizes,nodes,G in blocks for z,e in nodes if z})
    for val in (Q(0), Q(1,3**11), Q(1,3**10), -Q(1,3**11)):
        yield 'constant '+str(val),{():Q(1),**dict.fromkeys(keys,val)}
    mats=[]
    for sizes,nodes,G in blocks:
        data=np.zeros((len(nodes),len(keys)+1))
        for i,(z,e) in enumerate(nodes):
            j=keys.index(z) if z else -1
            data[i,j]=3.**(-e-(11 if z else 0))
        g=np.array(G,dtype=float)
        mats.append(data.T@np.linalg.solve(g,data)/float(boundary.norm(sizes)))
    for weights in ((1,1,1,1),(1,1,3,3)):
        H=sum(w*M for w,M in zip(weights,mats))
        optimum=np.linalg.solve(H[:-1,:-1],-H[:-1,-1])
        values={k:Q(float(x)).limit_denominator(1000)/3**11 for k,x in zip(keys,optimum)}
        yield 'weighted fit '+str(weights),{():Q(1),**values}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('mirrors')
    parser.add_argument('orders')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    blocks=matrices()
    rows,keys,cuts,terms=split.ref.get_problem(args.mirrors)
    old=split.ref.load_assignment(split.ref.ORDER/'assignment.json.gz',keys)
    last=split.ref.load_assignment(split.REFL/'assignment.json.gz',keys)
    pairs,counts,first=split.collect(keys,old,last)
    cones,signs=split.full_model(pairs,terms)
    added=sorted(signs-set(keys)-{()})
    boundary_keys={z for _,nodes,_ in blocks for z,e in nodes if z}
    tail=sorted(boundary_keys-set(keys)-set(added))
    known=set(keys)
    order=keys+added+tail
    diagrams={k:split.ref.order.edges(k) for k in order}
    scores=split.ref.order.order_bounds(args.orders,sorted(set(diagrams.values())))
    exp={k:scores[g] for k,g in diagrams.items()}
    extra={k:split.power(-(exp[k]//2))*(Q(577350269,10**9) if exp[k]%2 else 1) for k in added}
    out=dict(boundary_keys=len(boundary_keys),new_coordinates=tail,attempts=[])
    first_feasible=True
    for method,v in targets(blocks):
        slack=gaps(blocks,v)
        record=dict(method=method,schur_gaps=list(map(str,slack)))
        out['attempts'].append(record)
        if min(slack)<0:
            continue
        if first_feasible:
            out['boundary_only']=[[k,str(v[k])] for k in sorted(boundary_keys)]
            first_feasible=False
        fixed=[{z:Q(1),():-x} for z,x in v.items() if z in known]
        absent={z:x for z,x in v.items() if z and z not in known}
        ans,status=split.fit(rows+fixed,keys,exp,cones,signs,{**extra,**absent},
                             8,Q(),False,True,True)
        record['six_copy_status']=status
        if ans is not None:
            assert all(ans.get(z,0)==x for z,x in v.items())
            assert gaps(blocks,ans)==slack
            items=[[i,str(ans[k])] for i,k in enumerate(order) if ans.get(k,0)]
            args.output.write_bytes(gzip.compress(json.dumps(items,separators=(',',':')).encode(),mtime=0))
            out.update(exact_joint=True,columns=len(order),nonzero_entries=len(items))
            break
    print(json.dumps(out,indent=2))


if __name__=='__main__':
    main()
