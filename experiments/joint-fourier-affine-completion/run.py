"""Fit the joint moment model on the complete sampled affine projection."""
import argparse
from collections import Counter
from fractions import Fraction as Q
import gzip
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("projected_model",EXP/"joint-fourier-erasure-projected-rows/run.py")
previous = module_from_spec(spec)
spec.loader.exec_module(previous)
free = previous.free
core = previous.sampled


def decode(terms):
    return {(k[0],tuple(k[1])) if k else ():Q(v) for k,v in terms}


def exact_basis(rows):
    raw = json.loads((EXP/"joint-fourier-exact-row-projection/result.json").read_text())
    sources = {i:(bg,b,r) for i,bg,b,r in rows}
    result = []
    for record in raw["basis"]:
        form = Counter()
        for i,x in record["source_rows"]:
            bg,b,reference = sources[i]
            row = core.audit.independent_row(bg,b)
            assert row==reference
            for key,value in row.items():
                form[key] += Q(x)*value
        clean = {k:c for k,c in form.items() if c}
        assert clean==decode(record["terms"])
        result.append(clean)
    assert len(result)==2
    return result


def substitute(form,replacements):
    out = Counter()
    for key,c in form.items():
        if key in replacements:
            for k,b in replacements[key].items():
                out[k] += c*b
        else:
            out[key] += c
    return {k:c for k,c in out.items() if c}


def reduce_model(data,eq,inequalities):
    inner,_,_,keys,width,all_blocks = data
    env = {k:core.audit.rational_radius(width[k]) for k in keys}
    substitutions = {}
    for form in eq:
        row = substitute(form,substitutions)
        pivot = max((k for k in row if k),key=lambda k:abs(row[k])*env[k])
        expression = {k:-c/row[pivot] for k,c in row.items() if k!=pivot}
        substitutions = {k:substitute(v,{pivot:expression}) for k,v in substitutions.items()}
        substitutions[pivot] = expression
    rebuilt = [(label,n,[substitute(r,substitutions) for r in forms])
               for label,n,forms in all_blocks]
    side = [substitute(r,substitutions) for r in inequalities]
    for k,expression in substitutions.items():
        for sign in (1,-1):
            r = {key:sign*c for key,c in expression.items()}
            r[()] = r.get((),0)+env[k]
            side.append({a:c for a,c in r.items() if c})
    inner = list(inner)
    inner[4] = rebuilt[:len(inner[4])]
    inner[5] = sorted({k for _,_,forms in inner[4] for form in forms for k in form if k})
    for i,r in enumerate(side):
        if r:
            rebuilt.append((("projected",i),1,[r]))
    return (inner,[k for k in keys if k not in substitutions],width,rebuilt),substitutions


def lift(args,rows,width,values,report):
    keys = sorted(width)
    reduced = []
    for _,_,_,original in rows:
        row = {k:c for k,c in original.items() if k not in values}
        constant = sum(c*values[k] for k,c in original.items() if k in values)
        if constant:
            row[()] = constant
        reduced.append(row)
    attempts,answer,separator = core.solve(values,rows,width,reduced,[k for k in keys if k not in values])
    result = dict(coordinates=len(keys),attempts=attempts)
    if answer is not None:
        entries = [[i,str(answer[k])] for i,k in enumerate(keys) if answer.get(k)]
        result.update(exact_completion=True,nonzero=core.replay(values,entries,keys,rows,width))
        args.witness.write_bytes(gzip.compress(json.dumps(entries,separators=(",",":")).encode(),mtime=0))
    if separator:
        result["separator"] = separator
    report["full_equations"] = result


def main():
    p = argparse.ArgumentParser()
    p.add_argument("widths")
    p.add_argument("report",type=Path)
    p.add_argument("witness",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    data = free.build(args.widths)
    rows,width,_,low,_ = previous.projection(args.widths,data[3])
    eq = exact_basis(rows)
    if args.verify:
        saved = json.loads(args.report.read_text())
        values = {():Q(1),**decode(saved["assignment"])}
        assert saved["replay"]==previous.exact_replay(data,values,rows,width,eq,low,True)
        full = saved.get("full_equations",{})
        if full.get("exact_completion"):
            entries = json.loads(gzip.decompress(args.witness.read_bytes()))
            assert core.replay(values,entries,sorted(width),rows,width)==full["nonzero"]
        elif full.get("separator"):
            lookup = {i:j for j,(i,*_) in enumerate(rows)}
            factors = [(lookup[i],Q(x)) for i,x in full["separator"]]
            assert core.check_dual(values,rows,width,factors,independent=True)>0
        print("exact joint certificate replayed",flush=True)
        return

    model,subs = reduce_model(data,eq,low)
    report = dict(coordinates=len(data[3]),equalities=len(eq),projected_inequalities=len(low),
                  free_coordinates=len(model[1]),attempts=[])
    free.save(args.report,report)
    sol,steps,_ = free.propose(*model)
    report["numerical"] = dict(status=str(sol.status),margin=sol.x[-1])
    free.save(args.report,report)
    for den in (10**9,10**13,10**16):
        point = {():Q(1),**{k:steps[k]*Q(round(x*den),den) for k,x in zip(model[1],sol.x)}}
        for k,c in subs.items():
            point[k] = sum(a*point[j] for j,a in c.items())
        four,_ = free.four.fit.common.assess(
            free.four.fit.common.entry_values(data[1],point,set(point)))
        fail = dict(fourier=four.get("excluded_masks",0),
                    spectral_ppt=len(free.joint.spectral.assess(data[0][4],point)["failures"]),
                    widths=sum(point[k]**2*3**data[4][k]>1 for k in data[3]),
                    projected=sum(free.four.evaluate(r,point)<0 for r in low))
        report["attempts"].append(dict(denominator=den,failures=fail))
        if any(fail.values()):
            continue
        report["replay"] = previous.exact_replay(data,point,rows,width,eq,low,True)
        report["assignment"] = [[k,str(point[k])] for k in data[3]]
        free.save(args.report,report)
        lift(args,rows,width,point,report)
        break
    free.save(args.report,report)
    print({k:v for k,v in report.items() if k!="assignment"},flush=True)


if __name__ == "__main__":
    main()
