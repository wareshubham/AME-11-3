"""Test fixed erasure moments in the affine three-copy PPT model."""
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from math import sqrt
from pathlib import Path
import argparse
import json
import sys

import clarabel
import numpy as np
from scipy.sparse import csc_matrix, coo_matrix
from sympy import Matrix

EXP = Path(__file__).resolve().parents[1]
PPT = EXP/"three-copy-positivity-bridge"
sys.path.insert(0,str(PPT))
from bridge import apply, transforms
from three_copy_factorized_sdp import factorized_model


def module(path,name):
    spec = spec_from_file_location(name,path)
    out = module_from_spec(spec)
    spec.loader.exec_module(out)
    return out


two = module(EXP/"free-erasure-two-site-lift/run.py","two_site_source")
old_checks = module(PPT/"replay.py","original_ppt_replay")
sys.path.insert(0,str(EXP/"nested-partial-transpose"))
from nested import assess


def affine_blocks(setup, keys, inverse):
    result = []
    for label,size,entries in setup[2]:
        forms = []
        for entry in entries:
            row = {k:sum(c*inverse[i][j] for i,c in entry.items()) for j,k in enumerate(keys)}
            forms.append({k:x for k,x in row.items() if x})
        result.append((label,size,forms))
    return result


def incumbent(pins):
    v = two.earlier.verify
    _,base,core,_ = v.old.load_six()
    first = v.old.ref.load(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    cases = list(v.records(base,first))
    order = two.earlier.keys_for(base,pins,core,cases)
    groups = two.independent.all_pairs(cases)
    order = sorted(set(order)|{k for nodes,_ in groups for k,_ in nodes if k})
    assert len(order)==64737
    archive = EXP/"free-erasure-two-site-stable/assignment.json.gz"
    values = two.earlier.read_values(archive,order)
    return {k:values.get(k,Q()) for k in [(),*order] if not k or k[0]==3}


def assemble(blocks, keys, pins, steps):
    n = len(keys)
    rhs, entries, cones, meta = [], [], [], []
    for i,(_,size,forms) in enumerate(blocks):
        coeff = [[sum(a*pins[k] for k,a in row.items() if k in pins)] +
                 [row.get(k,Q())*steps[k] for k in keys] for row in forms]
        def idx(i,j):
            a,b = sorted((i,j))
            return b*(b+1)//2+a
        stack = [[coeff[idx(r,c)][j] for c in range(size)]
                 for j in range(n+1) for r in range(size)]
        # Common kernel directions can be removed by congruence.
        if not any(any(row) for row in stack):
            continue
        keep = Matrix(stack).rref()[1]
        scale = max(abs(c) for row in coeff for c in row)
        start = len(rhs)
        for j,col in enumerate(keep):
            for row in keep[:j+1]:
                values = coeff[idx(row,col)]
                factor = (1 if row==col else sqrt(2))/float(scale)
                off = len(rhs)
                rhs.append(float(values[0])*factor)
                entries.extend((off,t,-float(c)*factor) for t,c in enumerate(values[1:]) if c)
                if row==col:
                    entries.append((off,n,1.0))
        cones.append(clarabel.PSDTriangleConeT(len(keep)))
        meta.append((i,keep,scale,start,len(rhs)))
    return rhs,entries,cones,meta


def proposal(blocks,keys,pins,width):
    steps = {k:Q(1,3**(width[k]//2)) for k in keys}
    rhs, entries, cones, meta = assemble(blocks,keys,pins,steps)
    n = len(keys)
    for t,k in enumerate(keys):
        rad = 3**(-0.5*(width[k]%2))
        for sign in (-1,1):
            entries.append((len(rhs),t,sign))
            rhs.append(rad)
    cones.append(clarabel.NonnegativeConeT(2*n))
    ri,ci,a = zip(*entries)
    A = coo_matrix((a,(ri,ci)),shape=(len(rhs),n+1)).tocsc()
    objective = np.zeros(n+1)
    objective[-1] = -1
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.max_threads = 1
    settings.max_iter = 120
    settings.time_limit = 60
    settings.chordal_decomposition_enable = False
    sol = clarabel.DefaultSolver(csc_matrix((n+1,n+1)),objective,A,np.array(rhs),cones,settings).solve()
    return sol,steps,meta


def rounded_factors(sol, meta, cutoff):
    factors = []
    for i,keep,scale,start,end in meta:
        values = sol.z[start:end]
        dual = np.zeros((len(keep),len(keep)))
        t = 0
        for j in range(len(keep)):
            for k in range(j+1):
                dual[j,k] = dual[k,j] = values[t]/(1 if j==k else sqrt(2))
                t += 1
        ev,vectors = np.linalg.eigh(dual)
        for eigenvalue, vec in zip(ev,vectors.T):
            if eigenvalue<=cutoff:
                continue
            q = [Q(round(x*10**14),10**14) for x in vec*sqrt(eigenvalue)]
            if any(q):
                factors.append((i,1/scale,list(zip(keep,q))))
    return factors


def combine(blocks,factors):
    combined = Counter()
    for block,weight,direction in factors:
        _,_,forms = blocks[block]
        for j,v in direction:
            for i,u in direction:
                row,col = sorted((i,j))
                for k,c in forms[col*(col+1)//2+row].items():
                    combined[k] += weight*u*v*c
    return combined


def separation(combined,pins,width):
    constant = sum(c*pins[k] for k,c in combined.items() if k in pins)
    span = sum(abs(c)*two.earlier.projection.rational_radius(width[k])
               for k,c in combined.items() if k not in pins)
    return constant+span


def independent_coefficients(setup,inverse,keys,factors):
    # Form a linear functional on the signed Schur weights first.
    weights = [Q() for _ in inverse]
    for block,scale,direction in factors:
        _,size,entries = setup[2][block]
        assert scale>0 and all(0<=j<size for j,_ in direction)
        v = dict(direction)
        assert len(v)==len(direction)
        pos = 0
        for j in range(size):
            for i in range(j+1):
                factor = scale*v.get(i,0)*v.get(j,0)*(1 if i==j else 2)
                if factor:
                    for at,c in entries[pos].items():
                        weights[at] += factor*c
                pos += 1
    return {k:sum(x*c for x,c in zip(weights,column) if x and c)
            for k,column in zip(keys,zip(*inverse),strict=True)}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("widths")
    p.add_argument("result",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    all_pins = two.earlier.projection.load(EXP/"free-erasure-grams/result.json")
    keys,inverse,_ = transforms()
    setup = factorized_model()
    blocks = affine_blocks(setup,keys,inverse)
    pins = {k:all_pins[k] for k in keys if k in all_pins}
    widths = two.earlier.projection.read_widths(args.widths,keys[1:])
    if args.verify:
        saved = json.loads(args.result.read_text())
        factors = [(i,Q(w),[(j,Q(v)) for j,v in direction])
                   for i,w,direction in saved["exact_separator"]]
        combined = independent_coefficients(setup,inverse,keys,factors)
        gap = separation(combined,pins,widths)
        assert gap == Q(saved["dual_upper_bound"]) < 0
        budget = sum(abs(combined[k])*two.earlier.projection.rational_radius(widths[k])
                     for k in pins if k)
        assert -gap/budget == Q(saved["normalized_pin_displacement_lower_bound"])
        print(dict(verified_factors=len(factors),upper_bound=float(gap),
                   normalized_displacement=float(-gap/budget)),flush=True)
        return
    present = incumbent(all_pins)
    assert all(present[k] == x for k,x in pins.items())
    audit = assess(blocks,present)
    result = dict(model_blocks=len(blocks),known_third=len(present)-1,
                  fixed_third=len(pins)-1,incumbent_complete_blocks=audit["fully_specified"],
                  incumbent_failures=[sum(bool(label[0])==b for label,_ in audit["failures"])
                                      for b in (False,True)])
    args.result.write_text(json.dumps(result,indent=2)+"\n")
    free = [k for k in keys if k not in pins]
    sol,steps,meta = proposal(blocks,free,pins,widths)
    result["solver"] = dict(status=str(sol.status),margin=sol.x[-1])
    args.result.write_text(json.dumps(result,indent=2)+"\n")
    if set(keys)<=present.keys():
        check,bad = old_checks.minors(setup,apply(inverse,[present[k] for k in keys]))
        assert [sum(bool(label[0])==b for label in bad) for b in (False,True)] == result["incumbent_failures"]
        result["incumbent_minors"] = check
        result["incumbent_projector_probabilities"] = list(map(str,old_checks.probabilities(present)))
    for den in (10**9,10**13,10**16):
        point = {**pins,**{k:steps[k]*Q(round(x*den),den) for k,x in zip(free,sol.x)}}
        if any(point[k]**2*3**e>1 for k,e in widths.items()) or assess(blocks,point)["failures"]:
            continue
        checked,bad = old_checks.minors(setup,apply(inverse,[point[k] for k in keys]))
        assert not bad
        prob = old_checks.probabilities(point)
        assert min(prob)>=0
        result.update(exact_ppt=True,exact_minors=checked,
                      projector_probabilities=list(map(str,prob)),
                      assignment=[[k,str(point[k])] for k in keys[1:]])
        break
    if not result.get("exact_ppt") and sol.x[-1]<0:
        for cutoff in (1e-4,1e-6,1e-8,1e-12,1e-18):
            factors = rounded_factors(sol,meta,cutoff)
            combined = combine(blocks,factors)
            gap = separation(combined,pins,widths)
            result["dual_upper_bound"] = str(gap)
            if gap>=0:
                continue
            independent = independent_coefficients(setup,inverse,keys,factors)
            assert all(combined[k]==independent[k] for k in keys)
            budget = sum(abs(combined[k])*two.earlier.projection.rational_radius(widths[k])
                         for k in pins if k)
            assert budget>0
            result.update(normalized_pin_displacement_lower_bound=str(-gap/budget),
                          factor_cutoff=cutoff,factors=len(factors),
                          exact_separator=[[i,str(weight),[[j,str(v)] for j,v in d]]
                                           for i,weight,d in factors])
            break
    args.result.write_text(json.dumps(result,indent=2)+"\n")
    print({k:v for k,v in result.items() if k not in
           ("assignment","exact_separator","dual_upper_bound")},flush=True)


if __name__ == "__main__":
    main()
