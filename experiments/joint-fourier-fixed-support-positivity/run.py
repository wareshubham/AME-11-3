"""Add every sampled reflection and swap test supported on the joint model."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]


def load(path,name):
    s = spec_from_file_location(name,EXP/path)
    m = module_from_spec(s)
    s.loader.exec_module(m)
    return m


affine = load("joint-fourier-affine-completion/run.py","affine_joint")
frozen = load("joint-fourier-reflection-lift/run.py","reflection_check")
free = affine.free
earlier,search,split = frozen.earlier,frozen.search,frozen.split


def linear(*terms):
    result = Counter()
    for k,v in terms:
        result[k] += v
    return {k:v for k,v in result.items() if v}


def model(args,rows,keep):
    base = sorted({k for _,_,_,row in rows for k in row if k})
    cuts = split.ref.mirrors(args.mirrors,base)
    closures = {k:split.ref.closures(k,c) for k,c in cuts.items()}
    original = split.ref.load_assignment(EXP/"six-copy-order-bounds/assignment.json.gz",base)
    past = split.ref.load_assignment(EXP/"six-copy-reflection/assignment.json.gz",base)
    sampled,_,_ = split.collect(base,original,past)
    cones,signs = split.full_model(sampled,closures)
    result = []
    for k in sorted(signs&keep):
        result.append((("sign",k),1,[{k:Q(1)}]))
    for (z,a,b),h in cones.items():
        if {z,a,b}<=keep:
            result.append((("reflection",z,a,b,h),2,
                           [{a:Q(3)**(-h)},{z:Q(1)},{b:Q(1)}]))
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20))
               for k in (3,4)}
    cases = list(search.raw_cases(centers))
    selected = [nodes for _,nodes in cases if all(k in keep for k,_ in nodes)]
    for g,h,d,t in sorted(set(selected)):
        for sign in (1,-1):
            off = linear((g[0],Q(1,3**g[1])),(h[0],Q(sign,3**h[1])))
            bottom = linear((d[0],Q(1,3**d[1])),(t[0],Q(sign,3**t[1])))
            result.append((("sector",g,h,d,t,sign),2,[{():1+Q(sign,3)},off,bottom]))
    return result,base,original,sorted(cuts.keys()&keep),len(selected)


def canonical_blocks(blocks):
    from sympy import Matrix

    seen = set()
    output = []
    for label,n,forms in blocks:
        if n==2:
            coeff = {key for form in forms for key in form}
            lines = []
            for k in sorted(coeff):
                a,b,c = (form.get(k,0) for form in forms)
                lines.extend(((a,b),(b,c)))
            if not lines:
                continue
            pivots = Matrix(lines).rref()[1]
            if len(pivots)==1:
                forms = [forms[0 if pivots[0]==0 else 2]]
                n = 1
        terms = tuple(tuple(sorted(row.items())) for row in forms)
        if not any(terms) or terms in seen:
            continue
        seen.add(terms)
        output.append((label,n,forms))
    return output


def independent(values,base,orig,square_keys):
    keep = values.keys()
    ref = earlier.verify.old.ref
    signs = closures = splits = 0
    for z in square_keys:
        cut = ref.find_cut(z)
        assert cut and values[z]>=0
        signs += 1
        for k,e,L in ref.closure_terms(z,cut):
            if k in keep:
                assert values[k]**2 <= values[z]*3**(L+2*e)
                closures += 1
    for k in range(3,7):
        for z in islice((key for key in base if key[0]==k and orig.get(key,0)),20):
            for _,(a,e),(b,f) in frozen.raw_splits(z):
                for k0 in (a,b):
                    if k0 in keep:
                        assert values[k0]>=0
                if {z,a,b}<=keep:
                    assert values[z]**2*3**(e+f) <= values[a]*values[b]
                    splits += 1
    sectors = [(k,nodes) for k,nodes in earlier.verify.records(base,orig)
               if all(z in keep for z,_ in nodes)]
    assert not earlier.direct_swap(sectors,values)
    return dict(reflection_squares=signs,reflection_closures=closures,
                split_grams=splits,sector_determinants=2*len(sectors))


def replay(point,details):
    data,rows,width,eq,low,blocks,base,original,square_keys,count = details
    assert not free.joint.spectral.assess(blocks,point)["failures"]
    report = affine.previous.exact_replay(data,point,rows,width,eq,low,True)
    report["sampled_positivity"] = independent(point,base,original,square_keys)
    assert report["sampled_positivity"]["sector_determinants"]==2*count
    return report


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("report",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    data = free.build(args.widths)
    rows,width,_,low,_ = affine.previous.projection(args.widths,data[3])
    eq = affine.exact_basis(rows)
    blocks,base,orig,square_keys,count = model(args,rows,set(data[3])|{()})
    details = data,rows,width,eq,low,blocks,base,orig,square_keys,count
    if args.verify:
        report = json.loads(args.report.read_text())
        point = {():Q(1),**affine.decode(report["assignment"])}
        assert replay(point,details)==report["replay"]
        print("exact supported positivity replayed",flush=True)
        return
    pack,subs = affine.reduce_model(data,eq,low)
    mapped = [(label,n,[affine.substitute(r,subs) for r in forms]) for label,n,forms in blocks]
    extra = canonical_blocks(mapped)
    pack[3].extend(extra)
    report = dict(coordinates=len(data[3]),equalities=len(eq),inequalities=len(low),
                  supported_model_blocks=len(blocks),added_compressed_blocks=len(extra),
                  attempts=[])
    free.save(args.report,report)
    sol,steps,_ = free.propose(*pack)
    report["numerical"] = dict(status=str(sol.status),margin=sol.x[-1])
    free.save(args.report,report)
    for den in (10**9,10**13,10**16):
        point = {():Q(1),**{k:steps[k]*Q(round(x*den),den) for k,x in zip(pack[1],sol.x)}}
        for k,form in subs.items():
            point[k] = free.four.evaluate(form,point)
        four,_ = free.four.fit.common.assess(free.four.fit.common.entry_values(data[1],point,set(point)))
        failures = dict(fourier=four.get("excluded_masks",0),
                        base=len(free.joint.spectral.assess(data[0][4],point)["failures"]),
                        sampled=len(free.joint.spectral.assess(blocks,point)["failures"]),
                        inequalities=sum(free.four.evaluate(r,point)<0 for r in low),
                        widths=sum(point[k]**2*3**data[4][k]>1 for k in data[3]))
        report["attempts"].append(dict(denominator=den,failures=failures))
        if not any(failures.values()):
            report["replay"] = replay(point,details)
            report["assignment"] = [[k,str(point[k])] for k in data[3]]
            break
    free.save(args.report,report)
    print({k:v for k,v in report.items() if k!="assignment"},flush=True)


if __name__ == "__main__":
    main()
