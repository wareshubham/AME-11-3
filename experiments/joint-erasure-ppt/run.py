"""Search and verify a common free spectral, erasure and PPT assignment."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import argparse
import json

EXP = Path(__file__).resolve().parents[1]


def load(path, name):
    spec = spec_from_file_location(name, EXP/path)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


ppt = load("free-erasure-ppt-section/run.py","ppt_section")
spectral = load("free-erasure-grams/run.py","erasure_spectral")


def instance(executable):
    third,inverse,_ = ppt.transforms()
    setup = ppt.factorized_model()
    base = spectral.model()+spectral.other_constraints()
    all_blocks = base+spectral.extra_constraints()+ppt.affine_blocks(setup,third,inverse)
    keys = sorted({k for _,_,forms in all_blocks for form in forms for k in form if k})
    width = spectral.widths(executable,keys)
    assert len(keys)==123 and len(third)==25
    return third,inverse,setup,base,all_blocks,keys,width


def replay(point,instance):
    third,inverse,setup,base,_,keys,width = instance
    assert set(point)=={(),*keys} and point[()]==1
    result = spectral.independent_replay(base,point,width)
    weights = ppt.apply(inverse,[point[k] for k in third])
    check,bad = ppt.old_checks.minors(setup,weights)
    assert check==1241 and not bad
    prob = ppt.old_checks.probabilities(point)
    assert min(prob)>=0
    result.update(ppt_blocks=len(setup[2]),ppt_principal_minors=check,
                  projector_probabilities=list(map(str,prob)))
    return result


def separator(sol,meta,blocks,width):
    pins = {():Q(1)}
    for cutoff in (1e-4,1e-6,1e-8,1e-12,1e-18):
        factors = ppt.rounded_factors(sol,meta,cutoff)
        coeff = ppt.combine(blocks,factors)
        bound = ppt.separation(coeff,pins,width)
        if bound < 0:
            return dict(exact_separator=[[i,str(w),[[j,str(x)] for j,x in direction]]
                                         for i,w,direction in factors],
                        dual_upper_bound=str(bound))
    return dict(last_dual_upper_bound=str(bound))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("widths")
    parser.add_argument("result",type=Path)
    parser.add_argument("--verify",action="store_true")
    args = parser.parse_args()
    data = instance(args.widths)
    third,_,setup,base,blocks,keys,width = data
    if args.verify:
        saved = json.loads(args.result.read_text())
        if "assignment" in saved:
            rows = saved["assignment"]
            point = {():Q(1),**{(k,tuple(w)):Q(v) for (k,w),v in rows}}
            assert len(rows)==len(keys)
            assert replay(point,data)==saved["replay"]
            print("exact joint assignment replayed",flush=True)
        else:
            factors = [(i,Q(w),[(j,Q(v)) for j,v in direction])
                       for i,w,direction in saved["exact_separator"]]
            assert all(w>0 and all(0<=j<blocks[i][1] for j,_ in direction)
                       for i,w,direction in factors)
            bound = ppt.separation(ppt.combine(blocks,factors),{():Q(1)},width)
            assert bound==Q(saved["dual_upper_bound"])<0
            print("exact joint separator replayed",flush=True)
        return
    report = dict(coordinates=len(keys),third_moments=len(third)-1,base_blocks=len(base),
                  ppt_blocks=len(setup[2]),proposal_blocks=len(blocks))
    args.result.write_text(json.dumps(report,indent=2)+"\n")
    sol,steps,meta = ppt.proposal(blocks,keys,{():Q(1)},width)
    report["numerical"] = dict(status=str(sol.status),margin=sol.x[-1])
    report["reconstruction"] = []
    args.result.write_text(json.dumps(report,indent=2)+"\n")
    for den in (10**9,10**13,10**16):
        point = {():Q(1),**{k:steps[k]*Q(round(x*den),den) for k,x in zip(keys,sol.x)}}
        failed = spectral.assess(blocks,point)["failures"]
        radii = sum(point[k]**2*3**e>1 for k,e in width.items())
        report["reconstruction"].append(dict(denominator=den,failed_blocks=len(failed),
                                             failed_widths=radii))
        if failed or radii:
            continue
        report["replay"] = replay(point,data)
        report["assignment"] = [[k,str(point[k])] for k in keys]
        break
    if "assignment" not in report and sol.x[-1]<0:
        report.update(separator(sol,meta,blocks,width))
    args.result.write_text(json.dumps(report,indent=2)+"\n")
    print({k:v for k,v in report.items() if k not in ("assignment","exact_separator")},flush=True)


if __name__ == "__main__":
    main()
