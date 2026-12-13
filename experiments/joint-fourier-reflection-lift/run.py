"""Audit and fit the sampled reflection and signed sectors with the Fourier pins."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("sampled_positivity",EXP/"joint-ppt-sampled-positivity/run.py")
old = module_from_spec(spec)
spec.loader.exec_module(old)
earlier,search,split = old.earlier,old.search,old.split


def raw_splits(key):
    raw = earlier.verify.old.prior
    k,_ = key
    universe = set(range(2*k))
    for n in range(max(1,2*k-6),min(6,2*k-1)+1):
        for indices in combinations(range(1,2*k),n-1):
            side = {0,*indices}
            yield sorted(side),raw.double(key,side),raw.double(key,universe-side)


def independent_example(example,centers,pins):
    ref = earlier.verify.old.ref
    if "sign" in example:
        k = example["sign"]
        cut = ref.find_cut(k)
        if cut:
            assert pins[k]<0
            return dict(kind="reflection square",center=k,cut=cut,value=str(pins[k]))
        for center in centers:
            for side,(a,e),(b,f) in raw_splits(center):
                if k in (a,b):
                    assert pins[k]<0
                    return dict(kind="split diagonal",center=center,side=side,
                                diagonals=[(a,e),(b,f)],negative=k,value=str(pins[k]))
    else:
        z,a,b,h = (example[name] for name in ("center","left","right","exponent"))
        if z in centers:
            for side,(left,e),(right,f) in raw_splits(z):
                if sorted((a,b))==sorted((left,right)) and h==e+f:
                    assert pins[left]*pins[right]-pins[z]**2*3**h==Q(example["determinant"])<0
                    return dict(kind="sampled split",center=z,side=side,
                                diagonals=[(left,e),(right,f)],determinant=example["determinant"])
        k = b if a==() else a
        assert a==() or b==()
        cut = ref.find_cut(k)
        for term,e,L in ref.closure_terms(k,cut):
            if term==z and h==-2*e-L:
                assert pins[k]-Q(3)**h*pins[z]**2==Q(example["determinant"])<0
                return dict(kind="reflection closure",center=k,cut=cut,closed=z,splice=e,
                            identity_pairs=L,determinant=example["determinant"])
    raise ValueError("no independent raw source for the fixed violation")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mirrors")
    parser.add_argument("widths")
    parser.add_argument("report",type=Path)
    parser.add_argument("witness",type=Path)
    args = parser.parse_args()
    source = EXP/"joint-fourier-affine-completion"
    pinned_rows = json.loads((source/"result.json").read_text())["assignment"]
    pins = {():Q(1),**{(k,tuple(w)):Q(x) for (k,w),x in pinned_rows}}
    rows,base,_,closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    past = split.ref.load_assignment(EXP/"six-copy-reflection/assignment.json.gz",base)
    sampled,counts,_ = split.collect(base,original,past)
    cones,signs = split.full_model(sampled,closures)
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20))
               for k in range(3,7)}
    cases = list(search.raw_cases({k:centers[k] for k in (3,4)}))
    known = [(k,nodes) for k,nodes in cases if all(z in pins for z,_ in nodes)]
    failures = old.fixed_failures(cones,signs,pins)
    sector_fail = earlier.direct_swap(known,pins)
    report = dict(seed=113006,pins=len(pins)-1,splits=counts["splits"],fixed_failures=failures,
                  fully_pinned_sectors=len(known),fixed_sector_failures=sector_fail,attempts=[])
    if failures:
        sampled_centers = {z for group in centers.values() for z in group}
        report["independent_reflection_failures"] = [
            independent_example(f,sampled_centers,pins) for f in failures]
        linear = []
        for f in failures:
            if f.get("exponent")!=0 or f["left"]!=f["right"]:
                continue
            center,diagonal = f["center"],f["left"]
            sign = 1 if pins[center]>=0 else -1
            residual = pins[diagonal]-sign*pins[center]
            assert residual<0
            linear.append(dict(terms=[[diagonal,"1"],[center,str(-sign)]],
                               residual=str(residual)))
        report["violated_linear_gram_cuts"] = linear
    if sector_fail:
        other = [(k,nodes) for k,nodes in earlier.verify.records(base,original)
                 if all(z in pins for z,_ in nodes)]
        assert len(other)==len(known) and earlier.direct_swap(other,pins)==sector_fail
        k,nodes = next((k,nodes) for k,nodes in other if earlier.direct_swap([(k,nodes)],pins))
        g,h,d,t = [search.value(pins,node) for node in nodes]
        signs_bad = {s:str((1+Q(s,3))*(d+s*t)-(g+s*h)**2)
                     for s in (1,-1) if (1+Q(s,3))*(d+s*t)<(g+s*h)**2}
        report["independent_sector_example"] = dict(copy_count=k,raw_nodes=nodes,
                                                    determinants=signs_bad)
    args.report.write_text(json.dumps(report,indent=2)+"\n")
    if failures or sector_fail:
        print({k:v for k,v in report.items() if k!="fixed_failures"},flush=True)
        return
    base_order = sorted(set(base)|set(pins)-{()})
    value = earlier.read_values(source/"assignment.json.gz",base_order)
    assert all(value.get(k,0)==x for k,x in pins.items())
    order = earlier.keys_for(base,pins,signs,cases)
    widths = earlier.projection.read_widths(args.widths,order)
    unique = sorted({nodes for _,nodes in cases})
    needed = {edge:h for edge,h in cones.items() if not set(edge)<=pins.keys()}
    accepted = None
    for signed in (False,True):
        point,info = search.solve("secants",rows,needed,signs,order,widths,value,
                                  set(pins)-{()}, {}, unique if signed else [],anchor=signed)
        report["attempts"].append(dict(signed=signed,**info))
        args.report.write_text(json.dumps(report,indent=2)+"\n")
        print(info,flush=True)
        if point is None:
            continue
        assert split.audit(point,signs,cones)==(0,0)
        assert all(point.get(k,0)==x for k,x in pins.items())
        accepted = value = point
        report["signed"] = signed
    if accepted is not None:
        ver = earlier.verify
        regen,raw_base,_,records = ver.old.load_six()
        assert raw_base==base
        checks = ver.old.verify_six(regen,base,order,records,accepted,args.widths)
        if report["signed"]:
            assert not earlier.direct_swap(list(ver.records(base,original)),accepted)
        report["replay"] = checks
        report["exact_completion"] = True
        search.lift.save(args.witness,order,accepted)
    args.report.write_text(json.dumps(report,indent=2)+"\n")


if __name__ == "__main__":
    main()
