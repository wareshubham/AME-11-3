"""Audit the exact projection of sampled rows onto 105 fixed moments."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, islice, permutations
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
EXP = ROOT/"experiments"
sys.path[:0] = [str(ROOT/"handovers/six-copy-contractions"), str(EXP/"six-copy-swap-resolved")]
from check_examples import reduce_network
from search import backgrounds, relation


def load(path):
    raw = json.loads(path.read_text())["assignment"]
    out = {(k,tuple(w)):Q(v) for (k,w),v in raw}
    assert len(out) == len(raw) == 105
    return {():Q(1),**out}


def rational_radius(e, outward=True):
    # Square verifies this rational upper bound on 1/sqrt(3).
    rational = Q(577350269+outward,10**9)
    assert (3*rational*rational > 1) == outward
    return Q(1,3**(e//2)) * (rational if e%2 else 1)


def read_widths(executable, keys):
    raw = "".join(" ".join(map(str,(k,11,*w)))+"\n" for k,w in keys)
    run = subprocess.run([executable],input=raw,text=True,capture_output=True,check=True)
    return dict(zip(keys,map(int,run.stdout.split()),strict=True))


def independent_row(background, base):
    # Compose the local signed four-wire permutations in raw wire labels.
    group = list(permutations(range(6)))
    tail = group[base]
    reduced = []
    for active in permutations(range(4)):
        p = active+(4,5)
        image = tuple(tail[j] for j in p)
        raw = [group[i] for i in background]+[image]
        key,e = reduce_network(raw)
        key = (key[0],tuple(key[1])) if key else ()
        sign = (-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))
        reduced.append((key,e,sign))
    overall = max(e for _,e,_ in reduced)
    row = Counter()
    for k,e,sign in reduced:
        row[k] += sign*Q(3)**(overall-e)
    return {k:c for k,c in row.items() if c}


def independent_width(key):
    k, word = key
    group = list(permutations(range(k)))
    edges = [(i,k+j) for p in (group[q] for q in word) for i,j in enumerate(p)]
    masks = range(1<<(2*k))
    cut_width = [sum(((mask>>i)^(mask>>j))&1 for i,j in edges) for mask in masks]
    cost = [0]*len(masks)
    for mask in masks[1:]:
        before = [mask^(1<<i) for i in range(2*k) if (mask>>i)&1]
        cost[mask] = min(cost[p]+abs(cut_width[p]-cut_width[mask]) for p in before)
    assert cost[-1]%2 == 0
    return 11*k-cost[-1]//2


def main():
    exe, destination = sys.argv[1:]
    latest = load(EXP/"free-erasure-grams/result.json")
    prior = load(EXP/"nested-partial-transpose/fit.json")
    assert latest.keys() == prior.keys()
    selected = []
    nonempty = 0
    for number, (bg,base) in enumerate(islice(backgrounds(113006),30000),1):
        row = relation(bg,base)
        nonempty += bool(row)
        if set(row) & (latest.keys()-{()}):
            selected.append((number,bg,base,row))
    unknown = sorted({k for _,_,_,r in selected for k in r if k not in latest})
    widths = read_widths(exe,unknown)
    counts = {label: Counter(compatible=0,incompatible=0) for label in ("free","nested")}
    first = {}
    witnesses = {}
    tightest = {}
    inward_completions = Counter()
    fixed = 0
    for number,bg,base,row in selected:
        inside = {k:c for k,c in row.items() if k in latest}
        outside = {k:c for k,c in row.items() if k not in latest}
        fixed += not outside
        radius = sum(abs(c)*rational_radius(widths[k]) for k,c in outside.items())
        inner = sum(abs(c)*rational_radius(widths[k], False) for k,c in outside.items())
        for label, values in (("free",latest),("nested",prior)):
            residual = sum(c*values[k] for k,c in inside.items())
            inward_completions[label] += abs(residual) <= inner
            if inner:
                use = abs(residual)/inner
                if label not in tightest or use > tightest[label][0]:
                    tightest[label] = (use,number,bg,base,row,outside,values)
            if abs(residual) <= radius:
                counts[label]["compatible"] += 1
                continue
            counts[label]["incompatible"] += 1
            if label not in first or (not outside and first[label]["unknown_terms"]):
                first[label] = dict(row=number, background=bg, base=base,
                                    terms=[[k,str(c)] for k,c in sorted(row.items())],
                                    unknown_widths=[[k,widths[k]] for k in sorted(outside)],
                                    unknown_terms=len(outside), pinned_sum=str(residual),
                                    unknown_allowance=str(radius), gap=str(abs(residual)-radius))
                witnesses[label] = row, outside, values
    for label, result in first.items():
        row, outside, values = witnesses[label]
        separate = independent_row(result["background"], result["base"])
        assert separate == row
        proof_widths = {k:independent_width(k) for k in outside}
        assert all(e == widths[k] for k,e in proof_widths.items())
        pinned = sum(c*values[k] for k,c in separate.items() if k in values)
        bound = sum(abs(separate[k])*rational_radius(e) for k,e in proof_widths.items())
        assert abs(pinned)-bound == Q(result["gap"]) > 0
    audited = {}
    for label, (use,number,bg,base,row,outside,values) in tightest.items():
        rebuilt = independent_row(bg,base)
        assert rebuilt == row
        proof_widths = {k:independent_width(k) for k in outside}
        assert all(e == widths[k] for k,e in proof_widths.items())
        inner = sum(abs(rebuilt[k])*rational_radius(e, False) for k,e in proof_widths.items())
        residual = sum(c*values[k] for k,c in rebuilt.items() if k in values)
        assert abs(residual)/inner == use
        # The same fraction of each interval can fill the exact residual of this row.
        if use <= 1:
            completion = {k:-residual/inner*(1 if c>0 else -1)*rational_radius(proof_widths[k],False)
                          for k,c in outside.items()}
            assert all(x*x*3**proof_widths[k] <= 1 for k,x in completion.items())
            assert residual + sum(outside[k]*x for k,x in completion.items()) == 0
        audited[label] = dict(row=number, background=bg, base=base, usage=str(use),
                              unknown_terms=len(outside))
    out = dict(rows=30000, nonempty=nonempty, touched=len(selected), fully_pinned=fixed,
               unknown_coordinates=len(unknown), exact_counts=counts, certificates=first,
               inward_completions=inward_completions, independent_tightest=audited)
    Path(destination).write_text(json.dumps(out,indent=2)+"\n")
    print({k:v for k,v in out.items() if k not in ("certificates","independent_tightest")},flush=True)


if __name__ == "__main__":
    main()
