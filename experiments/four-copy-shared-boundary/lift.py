"""Seek an exact lift of a Fourier assignment into the existing six-copy model."""
from fractions import Fraction as Q
from importlib.util import module_from_spec,spec_from_file_location
import argparse
import gzip
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
spec=spec_from_file_location('shared_gram',HERE/'check.py')
common=module_from_spec(spec)
spec.loader.exec_module(common)
split=common.bd.split


def problem(mirrors,orders,fit):
    rows,keys,cuts,terms=split.ref.get_problem(mirrors)
    old=split.ref.load_assignment(split.ref.ORDER/'assignment.json.gz',keys)
    last=split.ref.load_assignment(split.REFL/'assignment.json.gz',keys)
    pairs,counts,_=split.collect(keys,old,last)
    cones,signs=split.full_model(pairs,terms)
    base=set(keys)
    added=sorted(signs-base-{()})
    tail=[(k,tuple(w)) for k,w in json.loads((common.OLD/'joint.json').read_text())['new_coordinates']]
    target={(k,tuple(w)):Q(v) for (k,w),v in fit['assignment']}
    order=keys+added+tail
    order+=sorted(set(target)-set(order))
    diagrams={k:split.ref.order.edges(k) for k in order}
    scores=split.ref.order.order_bounds(orders,sorted(set(diagrams.values())))
    exp={k:scores[g] for k,g in diagrams.items()}
    extra={k:split.power(-(exp[k]//2))*(Q(577350269,10**9) if exp[k]%2 else 1) for k in added}
    return rows,keys,cones,signs,order,target,exp,extra


def save(path,order,v):
    entries=[[i,str(v[k])] for i,k in enumerate(order) if v.get(k,0)]
    path.write_bytes(gzip.compress(json.dumps(entries,separators=(',',':')).encode(),mtime=0))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('mirrors')
    parser.add_argument('orders')
    parser.add_argument('fit',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    rows,keys,cones,signs,order,targets,exp,extra=problem(args.mirrors,args.orders,
                                                        json.loads(args.fit.read_text()))
    base=set(keys)
    pins=[{k:Q(1),():-x} for k,x in targets.items() if k in base]
    fixed={**extra,**{k:v for k,v in targets.items() if k not in base}}
    ans,status=split.fit(rows+pins,keys,exp,cones,signs,fixed,8,Q(),False,True,True)
    result=dict(status=status,columns=len(order),pinned_in_rows=len(pins),exact=ans is not None)
    if ans:
        assert all(ans.get(k,0)==x for k,x in targets.items())
        save(args.output.with_suffix('.json.gz'),order,ans)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result)


if __name__=='__main__':
    main()
