"""Project both sampled row spaces onto the shared moments exactly."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("project", EXP / "joint-fourier-exact-row-projection/run.py")
method = module_from_spec(spec)
spec.loader.exec_module(method)
core = method.core


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    witness = json.loads((EXP / "joint-fourier-all-supported-splits/result.json").read_text())
    shared = {():Q(1), **method.decode(witness["assignment"])}
    keep = set(shared)
    prior = json.loads((EXP / "joint-fourier-exact-row-projection/result.json").read_text())
    rows = [(i+offset,bg,tail,row)
            for seed,offset in ((113006,0),(113007,30000))
            for i,(bg,tail) in enumerate(islice(core.backgrounds(seed),30000),1)
            if (row:=core.relation(bg,tail))]
    diagrams = {i:(bg,tail) for i,bg,tail,_ in rows}
    source_rows = {i:r for i,_,_,r in rows}
    assert len(keep)==897 and len(rows)==5940+6567
    omitted = {k for _,_,_,row in rows for k in row}-keep
    pivots,history,emitted,updates = method.project(rows,keep)
    basis = {k:form for k,_,form in emitted}
    assert len(basis)==len(emitted)
    rank = len(pivots)
    deleted = rank-len(basis)
    del pivots
    for old in prior["basis"]:
        form = method.decode(old["terms"])
        while form:
            k = min(j for j in form if j)
            method.add_scaled(form,basis[k],-form[k])
    raw = {}
    records = []
    for _,i,form in emitted:
        combination = method.source_combo(history,i)
        replay = {}
        for j,c in sorted(combination.items()):
            if j not in raw:
                raw[j] = core.audit.independent_row(*diagrams[j])
                assert raw[j] == source_rows[j]
            method.add_scaled(replay,raw[j],c)
        assert replay == form and form.keys() <= keep
        value = sum(c*shared[k] for k,c in replay.items())
        records.append(dict(terms=method.encoded(form), residual=str(value),
                            source_rows=[dict(seed=113006 if j<=30000 else 113007,
                                              occurrence_one_based=(j-1)%30000+1,
                                              background=diagrams[j][0],tail=diagrams[j][1],
                                              weight=str(c)) for j,c in sorted(combination.items())]))
    modular_full = method.modular_rank(rows)
    modular_omitted = method.modular_rank(rows,omitted)
    assert modular_full==rank and modular_omitted==deleted
    report = dict(seeds=[113006,113007],sampled_occurrences=60000,nonempty_rows=len(rows),
                  retained_nonconstant=len(keep)-1,omitted_columns=len(omitted),
                  full_rank=rank,omitted_rank=deleted,retained_rank=len(basis),
                  previous_retained_rank=prior["retained_rank"],
                  violated_rows=sum(bool(Q(r["residual"])) for r in records),
                  sparse_elimination_updates=updates,raw_rows_replayed=len(raw),
                  modular_prime=1000003,basis=records)
    args.output.write_text(json.dumps(report,indent=2)+"\n")
    print({k:v for k,v in report.items() if k!="basis"},flush=True)


if __name__ == "__main__":
    main()
