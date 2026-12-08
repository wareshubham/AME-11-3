"""Check rational spectral measures and their nodewise conditional moments."""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
import gzip
import json
from pathlib import Path
import subprocess

from nested_replay import TYPES, basis, diagram, erasure_slacks, extend, fractional_audit, power_scale, preserved_inputs, prev


def check(path,widths,require_flat=True):
    obj=json.loads(gzip.decompress(path.read_bytes()))
    values={():Q(1),**{(k,tuple(w)):Q(v) for (k,w),v in obj['assignment']}}
    masses=defaultdict(dict)
    joints=defaultdict(dict)
    for c,x,w in obj['marginals']:
        m=masses[tuple(c)]
        x,w=Q(x),Q(w)
        assert x not in m and -1<=x<=1 and w>0
        m[x]=w
    for c,s,x,y,w in obj['cells']:
        x,y,w=Q(x),Q(y),Q(w)
        c=tuple(c); j=joints[c,s]
        assert (x,y) not in j and w>0 and x in masses[c] and y in masses[extend(c,s)]
        j[x,y]=w
    edges={(c,s) for c in TYPES for s in (0,1)}
    assert joints.keys()==edges and masses.keys()==set(TYPES)|{extend(c,s) for c,s in edges}
    flat_failures=0; total=0; entries=set()
    for c in TYPES:
        both=[]
        for s in (0,1):
            parent=extend(c,s); j=joints[c,s]
            xdist=defaultdict(Q); ydist=defaultdict(Q); first=defaultdict(Q); second=defaultdict(Q)
            terms=defaultdict(Q)
            for (x,y),mass in j.items():
                xdist[x]+=mass; ydist[y]+=mass; first[x]+=mass*y; second[x]+=mass*y*y
                for a,b in basis(6): terms[a,b]+=mass*x**a*y**b
            assert dict(xdist)==masses[c] and dict(ydist)==masses[parent] and sum(xdist.values())==1
            h=Q(3)**(power_scale(c,s)-c[1]-1)
            for x,w in xdist.items():
                assert first[x]==w*h*x
                if c[1]==5 and second[x]!=w/3: flat_failures+=1
            if parent[1]==6:
                mu=Q(3)**(5-sum(parent[:2]))
                assert ydist=={-1:(Q(1,3)-mu)/2,0:Q(2,3),1:(Q(1,3)+mu)/2}
            both.append({x:v/h**2 for x,v in second.items()})
            for (a,b),v in terms.items():
                key,f=diagram(c,s,a,b)
                assert v==f*values[key]
                entries.add(key)
            total+=len(terms)
        assert both[0]==both[1]
    assert values.keys()==entries
    if require_flat: assert not flat_failures, 'the atomwise flat-square condition failed'
    keys=sorted(entries-{()})
    lines=''.join(' '.join(map(str,(k,len(w),*w)))+'\n' for k,w in keys)
    proc=subprocess.run([widths],input=lines,text=True,capture_output=True,check=True)
    assert all(values[k]**2*3**e<=1 for k,e in zip(keys,map(int,proc.stdout.split()),strict=True))
    assert not prev.finite_audit(prev.spectral_model(),values)[0]
    slacks=erasure_slacks(values)
    assert min(slacks.values())>=0
    fractional=fractional_audit(values)
    assert not fractional['failures']
    return dict(fractional_mass=fractional, preserved_fourier_and_low_degree=preserved_inputs(values),cubic_quartic_violations=[a for a,v in slacks.items() if v<0],edge_laws=len(edges),marginal_laws=len(masses),positive_cells=len(obj['cells']),
                mixed_moment_identities=total,conditional_square_failures=flat_failures,terminal_bounds=len(keys))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('widths')
    p.add_argument('certificate',type=Path)
    p.add_argument('--sibling-only',action='store_true',
                   help='audit the earlier trial which did not impose flatness')
    args=p.parse_args()
    print(json.dumps(check(args.certificate,args.widths,not args.sibling_only),indent=2))
