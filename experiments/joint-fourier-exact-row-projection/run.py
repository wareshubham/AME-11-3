"""Produce and independently replay the complete retained affine row space."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("sample_equations",EXP/"free-erasure-common-equations/check.py")
core = module_from_spec(spec)
spec.loader.exec_module(core)


def add_scaled(row, other, scale):
    for k,c in other.items():
        v = row.get(k,0)+scale*c
        if v:
            row[k] = v
        else:
            row.pop(k,None)


def project(rows,keep):
    # Constant is the final column, after all retained unknowns.
    def priority(k):
        return (2 if not k else int(k in keep), k)

    pivots = {}
    history = []
    emitted = []
    used = 0
    for index,_,_,original in rows:
        row = original.copy()
        parents = []
        while row:
            k = min(row,key=priority)
            scale = row[k]
            if k not in pivots:
                assert k, "nonzero constant identity"
                form = {j:c/scale for j,c in row.items()}
                i = len(history)
                pivots[k] = (form,i)
                history.append((index,scale,parents))
                if k in keep:
                    assert row.keys()<=keep
                    emitted.append((k,i,form))
                break
            other,j = pivots[k]
            parents.append((j,-scale))
            add_scaled(row,other,-scale)
            used += 1
    return pivots,history,emitted,used


def source_combo(history,index):
    pending = {index:Q(1)}
    result = Counter()
    # Decreasing order makes all contributions to a node arrive before it is expanded.
    for i in range(index,-1,-1):
        current = pending.pop(i,0)
        if not current:
            continue
        source,scale,parents = history[i]
        coeff = current/scale
        result[source] += coeff
        for j,w in parents:
            pending[j] = pending.get(j,0)+coeff*w
    return {i:v for i,v in result.items() if v}


def modular_rank(rows, columns=None, prime=1000003):
    pivots = {}
    for _,_,_,original in reversed(rows):
        row = {k:c.numerator*pow(c.denominator,-1,prime)%prime for k,c in original.items()
               if columns is None or k in columns}
        row = {k:v for k,v in row.items() if v}
        while row:
            k = max(row)
            factor = row[k]
            if k not in pivots:
                inv = pow(factor,-1,prime)
                pivots[k] = {j:(c*inv)%prime for j,c in row.items() if j!=k}
                break
            del row[k]
            for j,c in pivots[k].items():
                v = (row.get(j,0)-factor*c)%prime
                if v:
                    row[j] = v
                else:
                    row.pop(j,None)
    return len(pivots)


def encoded(row):
    return [[k,str(v)] for k,v in sorted(row.items()) if v]


def decode(terms):
    return {(k[0],tuple(k[1])) if k else ():Q(v) for k,v in terms}


def verify_basis(rows,keep,records,prior,moments):
    sources = {i:r for i,_,_,r in rows}
    diagrams = {i:(bg,b) for i,bg,b,_ in rows}
    checked = {}
    basis = {}
    failures = 0
    for record in records:
        original = {}
        for i,weight in record["source_rows"]:
            if i not in checked:
                checked[i] = core.audit.independent_row(*diagrams[i])
                assert checked[i]==sources[i]
            add_scaled(original,checked[i],Q(weight))
        row = decode(record["terms"])
        assert row==original and row.keys()<=keep
        pivot = min(k for k in row if k)
        assert row[pivot]==1 and pivot not in basis
        basis[pivot] = row
        residual = sum(a*moments[k] for k,a in row.items())
        assert residual==Q(record["archived_residual"])
        failures += bool(residual)
    def in_basis(form):
        form = form.copy()
        while form:
            k = min((k for k in form if k),default=())
            assert k in basis
            add_scaled(form,basis[k],-form[k])
    for row in (sources[327],prior):
        in_basis(row)
    return failures


def main():
    p = argparse.ArgumentParser()
    p.add_argument("output",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    artifact = json.loads((EXP/"joint-fourier-erasure-projected-rows/result.json").read_text())
    moments = {():Q(1),**decode(artifact["assignment"])}
    keep = set(moments)
    assert len(keep)==897
    rows = [(i,g,b,row) for i,(g,b) in enumerate(islice(core.backgrounds(113006),30000),1)
            if (row:=core.relation(g,b))]
    assert len(rows)==5940
    omitted = {k for _,_,_,r in rows for k in r}-keep
    prior = decode(json.loads((EXP/"joint-fourier-projected-witness-lift/result.json").read_text())
                   ["derived_form"]["terms"])
    if args.verify:
        saved = json.loads(args.output.read_text())
        assert verify_basis(rows,keep,saved["basis"],prior,moments)==saved["violated_basis_rows"]
        pivots,_,emitted,_ = project(rows,keep)
        assert len(pivots)==saved["full_rank"]
        assert len(emitted)==len(saved["basis"])==saved["retained_rank"]
        assert len(pivots)-len(emitted)==saved["omitted_rank"]
        assert modular_rank(rows)==saved["full_rank"]
        assert modular_rank(rows,omitted)==saved["omitted_rank"]
        print("exact projected basis replayed",flush=True)
        return
    pivots,history,emitted,used = project(rows,keep)
    records = []
    for _,i,form in emitted:
        source = source_combo(history,i)
        records.append(dict(terms=encoded(form),
                            source_rows=[[j,str(c)] for j,c in sorted(source.items())],
                            archived_residual=str(sum(a*moments[k] for k,a in form.items()))))
    failures = verify_basis(rows,keep,records,prior,moments)
    rank = len(pivots)
    dropped = rank-len(records)
    assert modular_rank(rows)==rank
    assert modular_rank(rows,omitted)==dropped
    report = dict(seed=113006,sampled_rows=30000,nonempty_rows=len(rows),retained=len(keep)-1,
                  omitted_columns=len(omitted),full_rank=rank,omitted_rank=dropped,
                  retained_rank=len(records),violated_basis_rows=failures,
                  sparse_elimination_updates=used,modular_prime=1000003,basis=records)
    args.output.write_text(json.dumps(report,separators=(",",":"))+"\n")
    print({k:v for k,v in report.items() if k!="basis"},flush=True)


if __name__ == "__main__":
    main()
