"""Join the reduced free moment model to necessary sampled row projections."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]


def load(path,name):
    spec = spec_from_file_location(name,EXP/path)
    out = module_from_spec(spec)
    spec.loader.exec_module(out)
    return out


free = load("joint-free-fourier-erasure-ppt/run.py","free_joint")
sampled = load("free-erasure-common-equations/check.py","sampled_rows")


def projection(exe,keys):
    rows = [(i,bg,b,r) for i,(bg,b) in enumerate(islice(sampled.backgrounds(113006),30000),1)
            if (r:=sampled.relation(bg,b))]
    width = sampled.audit.read_widths(exe,sorted(set(keys)|{k for _,_,_,r in rows for k in r if k}))
    eq,lo = free.four.projected([r for _,_,_,r in rows],set(keys)|{()},width)
    assert len(eq)==1
    left,right = sorted(eq[0])
    assert left and right and eq[0]=={left:1,right:-1} and width[left]==width[right]
    row_index,bg,b,row = next((i,bg,b,r) for i,bg,b,r in rows if i==327)
    assert row_index==327 and sampled.audit.independent_row(bg,b)==row
    assert {k:r/row[left] for k,r in row.items()}==eq[0]
    return rows,width,eq,lo,{right:left}


def quotient(form,replace):
    result = Counter()
    for k,c in form.items():
        result[replace.get(k,k)] += c
    return {k:c for k,c in result.items() if c}


def compress(data,replace,inequalities):
    inner,_,_,keys,width,blocks = data
    inner = list(inner)
    inner[4] = [(label,n,[quotient(x,replace) for x in forms]) for label,n,forms in inner[4]]
    inner[5] = sorted({replace.get(k,k) for k in inner[5]})
    out = inner[4]+[(label,n,[quotient(x,replace) for x in forms])
                    for label,n,forms in blocks[len(inner[4]):]]
    for i,row in enumerate(inequalities):
        form = quotient(row,replace)
        if form:
            out.append((("projected",i),1,[form]))
    return inner,[k for k in keys if k not in replace],width,out


def exact_rows(values,rows,width):
    reports = Counter(checked=0,fully_determined=0,failed=0)
    known = values.keys()
    for _,_,_,row in rows:
        if not (row.keys()&known)-{()}:
            continue
        reports["checked"] += 1
        offset = sum(c*values[k] for k,c in row.items() if k in known)
        outside = [abs(c)*sampled.audit.rational_radius(width[k])
                   for k,c in row.items() if k not in known]
        reports["fully_determined"] += not outside
        reports["failed"] += abs(offset)>sum(outside)
    return dict(reports)


def exact_replay(data,point,rows,width,eq,lo,include_projected):
    assert all(not free.four.evaluate(r,point) for r in eq)
    counts = exact_rows(point,rows,width)
    if include_projected:
        assert not counts["failed"]
        assert all(free.four.evaluate(r,point)>=0 for r in lo)
    return dict(moment_replay=free.exact_replay(data,point),row_replay=counts)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("widths")
    p.add_argument("result",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    data = free.build(args.widths)
    rows,width,eq,lo,replace = projection(args.widths,data[3])
    if args.verify:
        old = json.loads(args.result.read_text())
        point = {():Q(1),**{(k,tuple(w)):Q(x) for (k,w),x in old["assignment"]}}
        assert exact_replay(data,point,rows,width,eq,lo,old["included_projected_inequalities"])==old["replay"]
        print("exact projected joint certificate replayed",flush=True)
        return
    report = dict(seed=113006,sampled_rows=30000,coordinates=len(data[3]),
                  projected_equalities=len(eq),projected_inequalities=len(lo),attempts=[])
    free.save(args.result,report)
    for include in (True,False):
        pack = compress(data,replace,lo if include else [])
        sol,steps,meta = free.propose(*pack)
        summary = dict(projected=include,status=str(sol.status),margin=sol.x[-1],recoveries=[])
        report["attempts"].append(summary)
        free.save(args.result,report)
        for den in (10**9,10**13,10**16):
            point = {():Q(1),**{k:steps[k]*Q(round(x*den),den) for k,x in zip(pack[1],sol.x)}}
            for k,new in replace.items():
                point[k] = point[new]
            four,_ = free.four.fit.common.assess(
                free.four.fit.common.entry_values(data[1],point,set(point)))
            failed = dict(fourier=four.get("excluded_masks",0),
                          spectra_and_ppt=len(free.joint.spectral.assess(data[0][4],point)["failures"]),
                          width=sum(point[k]**2*3**data[4][k]>1 for k in data[3]),
                          projected=sum(free.four.evaluate(r,point)<0 for r in lo) if include else 0)
            summary["recoveries"].append(dict(denominator=den,failures=failed))
            if any(failed.values()):
                continue
            report["replay"] = exact_replay(data,point,rows,width,eq,lo,include)
            report["included_projected_inequalities"] = include
            report["assignment"] = [[k,str(point[k])] for k in data[3]]
            break
        free.save(args.result,report)
        if "assignment" in report:
            break
    print({k:v for k,v in report.items() if k!="assignment"},flush=True)


if __name__ == "__main__":
    main()
