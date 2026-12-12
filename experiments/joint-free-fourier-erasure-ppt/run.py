"""Use the same free moment coordinates in all three finite models."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
import json
from math import sqrt
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]


def module(path,name):
    spec = spec_from_file_location(name,EXP/path)
    result = module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


four = module("joint-ppt-shared-fourier/run.py","shared_fourier")
joint = module("joint-erasure-ppt/run.py","joint_erasure")
ppt = joint.ppt


def build(executable):
    inner = joint.instance(executable)
    _,_,_,_,base_blocks,base_keys,_ = inner
    model = four.fit.common.compile_model(four.fit.common.kernels(four.fit.common.SIZES))
    four_keys = {k for symbols,_ in model.values() for k,_ in symbols if k}
    keys = sorted(set(base_keys)|four_keys)
    width = four.width_audit.read_widths(executable,keys)
    assert len(four_keys)==818
    masks = four.fit.representatives(four.fit.common.SIZES)
    blocks = list(base_blocks)
    for m in masks:
        forms = [row for _,row in four.fit.exact_block(model,m)]
        depth = 5-m.bit_count()%2
        assert len(forms)==depth*(depth+1)//2
        blocks.append((("fourier",m),depth,forms))
    return inner,model,four_keys,keys,width,blocks


def propose(inner,keys,width,blocks):
    from scipy.sparse import csc_matrix,coo_matrix
    import clarabel
    import numpy as np

    base = inner[4]
    base_keys = inner[5]
    steps = {k:Q(1,3**(width[k]//2)) for k in keys}
    position = {k:i for i,k in enumerate(keys)}
    free = len(keys)
    rhs,local_entry,cones,meta = ppt.assemble(base,base_keys,{():Q(1)},steps)
    columns = [position[k] for k in base_keys]+[free]
    entries = [(i,columns[j],a) for i,j,a in local_entry]
    for j,(_,size,forms) in enumerate(blocks[len(base):],len(base)):
        scale = max(abs(c*steps[k] if k else c) for row in forms for k,c in row.items())
        start = len(rhs)
        pos = 0
        for col in range(size):
            for row in range(col+1):
                f = (1 if col==row else sqrt(2))/float(scale)
                field = forms[pos]
                pos += 1
                a = len(rhs)
                rhs.append(float(field.get((),0))*f)
                entries.extend((a,position[k],-float(c*steps[k])*f) for k,c in field.items() if k)
                if col==row:
                    entries.append((a,free,1.0))
        cones.append(clarabel.PSDTriangleConeT(size))
        meta.append((j,list(range(size)),scale,start,len(rhs)))
    for i,k in enumerate(keys):
        for sign in (-1,1):
            entries.append((len(rhs),i,sign))
            rhs.append(3**(-0.5*(width[k]%2)))
    cones.append(clarabel.NonnegativeConeT(2*free))
    ri,ci,a = zip(*entries)
    A = coo_matrix((a,(ri,ci)),shape=(len(rhs),free+1)).tocsc()
    objective = np.zeros(free+1)
    objective[-1] = -1
    settings = clarabel.DefaultSettings()
    settings.max_threads = 1
    settings.verbose = False
    settings.time_limit = 95
    settings.max_iter = 160
    settings.chordal_decomposition_enable = False
    s = clarabel.DefaultSolver(csc_matrix((free+1,free+1)),objective,A,np.array(rhs),
                               cones,settings).solve()
    return s,steps,meta


def exact_replay(data,values):
    inner,_,_,keys,width,_ = data
    assert {k for k in values if k} == set(keys)
    assert all(values[k]**2*3**width[k]<=1 for k in keys)
    report = joint.replay({k:values[k] for k in [(),*inner[5]]},inner)
    report["fourier"] = four.raw_replay(values)
    report["all_widths"] = len(keys)
    return report


def replay_separator(blocks,width,cert):
    factors = [(i,Q(w),[(j,Q(v)) for j,v in d])
               for i,w,d in cert["exact_separator"]]
    assert all(w>0 and all(0<=j<blocks[i][1] for j,_ in d) for i,w,d in factors)
    upper = ppt.separation(ppt.combine(blocks,factors),{():Q(1)},width)
    assert upper==Q(cert["dual_upper_bound"])<0
    return str(upper)


def save(path,answer):
    path.write_text(json.dumps(answer,separators=(",",":"))+"\n")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("widths")
    p.add_argument("result",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    data = build(args.widths)
    inner,model,four_keys,keys,width,blocks = data
    if args.verify:
        report = json.loads(args.result.read_text())
        if "assignment" in report:
            values = {():Q(1),**{(k,tuple(w)):Q(v) for (k,w),v in report["assignment"]}}
            assert exact_replay(data,values)==report["replay"]
        else:
            replay_separator(blocks,width,report)
        print("exact joint certificate replayed",flush=True)
        return
    report = dict(coordinates=len(keys),fourier=len(four_keys),erasure_ppt=len(inner[5]),
                  shared_coordinates=len(four_keys&set(inner[5])),blocks=len(blocks))
    save(args.result,report)
    sol,steps,meta = propose(inner,keys,width,blocks)
    report["proposal"] = dict(status=str(sol.status),margin=sol.x[-1])
    report["attempts"] = []
    save(args.result,report)
    for den in (10**9,10**13,10**16):
        value = {():Q(1),**{k:steps[k]*Q(round(x*den),den) for k,x in zip(keys,sol.x)}}
        other = len(joint.spectral.assess(inner[4],value)["failures"])
        accepted,_ = four.fit.common.assess(four.fit.common.entry_values(model,value,set(keys)|{()}))
        failed = accepted.get("excluded_masks",0)
        radii = sum(value[k]**2*3**e>1 for k,e in width.items())
        report["attempts"].append(dict(denominator=den,fourier_failures=failed,
                                       other_failures=other,width_failures=radii))
        if not (failed or radii or other):
            report["replay"] = exact_replay(data,value)
            report["assignment"] = [[k,str(value[k])] for k in keys]
            break
    if "assignment" not in report and sol.x[-1]<0:
        cert = joint.separator(sol,meta,blocks,width)
        if "exact_separator" in cert:
            report["independent_envelope"] = replay_separator(blocks,width,cert)
        report.update(cert)
    save(args.result,report)
    print({k:v for k,v in report.items() if k not in ("assignment","exact_separator")},flush=True)


if __name__ == "__main__":
    main()
