"""Fit free nested moments and verify their common finite relaxation."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
import json
from math import comb, isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
NESTED = EXP/"nested-partial-transpose"
sys.path.insert(0, str(NESTED))
from solve import assess, cut_types, model, node, other_constraints, search, widths
from nested_replay import erasure_slacks, fractional_audit, psd


def load_replay(directory, name):
    path = EXP/directory/"check.py"
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def affine(*items):
    row = Counter()
    for (key, coefficient), weight in items:
        row[key] += coefficient*weight
    return {key: v for key,v in row.items() if v}


def const(value):
    return affine((((), Q(1)), value))


def partial_gram(a, m, include_child):
    parent = a, 5, 6-a
    child = a-1, 5, 7-a
    def t(r):
        return node(parent, 0, r, 0)
    mu = Q(1, 3**a)
    k1 = Q(1,27)
    n = a+5
    k2 = Q(3)**(10-n-2-min(n-2,13-n))
    z = m*(k1-mu**2)
    g = z+m*(m-1)*(k2-mu**2)
    c3, c4 = (node(child,0,r,0) for r in (3,4))
    v13 = node(child,0,1,3)
    v23 = node(child,0,2,3)
    rows = [
        [const(1)],
        [{},const(Q(1,3)-mu**2)],
        [{},affine((t(3),1),(((),1),-mu/3)),affine((t(4),1),(((),1),-Q(1,9)))],
        [affine((t(3),1)),affine((t(4),1),(t(3),-mu)),
         affine((t(5),1),(t(3),-Q(1,3))),affine((t(6),1))],
        [{},const(z),{},affine((v13,Q(m,3)),(t(3),-m*mu)),const(g)],
    ]
    if include_child:
        b = affine((c3,Q(m,27)),(((),1),-m*mu*k1))
        rows.append([{},b,{},affine((v23,Q(m,9)),(t(3),-m*k1)),b,
                     affine((c4,Q(m,81)),(((),1),-m*k1*k1))])
    label = "child-square" if include_child else "balanced-ten-erasures"
    return ((parent,-2,label),len(rows),[v for row in rows for v in row])


def extra_constraints():
    blocks = [partial_gram(a,a,True) for a in range(2,6)]
    blocks.append(partial_gram(5,10,False))
    for a in range(1,6):
        n = a+5
        m = 10 if a == 5 else a
        cut = a, 5, 6-a
        k = sum((-1)**j*comb(m,j)*Q(3)**(10-n-j-min(n-j,11-n+j))
                for j in range(m+1))
        blocks.append(((cut,-2,"full-support"),2,[
            const(k),affine((node(cut,0,3,0),1),(((),1),-Q(1,3**(a+1)))),
            affine((node(cut,0,4,0),1),(((),1),-Q(1,9)))]))
    scale = 10**12
    for cut in cut_types():
        a,b,_ = cut
        second = Q(3)**(2*b-11)
        dimension = 3**(a+b)
        for sign in (1,-1):
            mu = Q(sign,3**a)
            u = (mu+second)/(1+mu)
            p = (second-mu*mu)/(1+2*mu+second)
            alpha = dimension*p - (dimension*p)//1
            upper_root = Q(1+isqrt(alpha.numerator*scale**2//alpha.denominator),scale)
            gap = max(Q(0),alpha*(1-upper_root))*(1+u)**3/dimension
            for degree,factor in [(3,Q(1)),(5,2*u*u-u+Q(3,4))]:
                lower = (1-p)*u**degree-p+factor*gap
                blocks.append(((cut,sign,"fractional-"+str(degree)),1,[
                    affine((node(cut,0,degree,0),sign),(((),1),-lower))]))
    return blocks


def independent_replay(base, values, exp):
    # Rebuild each original block and test the exact characteristic polynomial.
    checked = 0
    for _, size, entries in base:
        M = [[Q(0)]*size for _ in range(size)]
        terms = iter(entries)
        for i in range(size):
            for j in range(i+1):
                M[i][j] = M[j][i] = sum(c*values[k] for k,c in next(terms).items())
        assert psd(M)
        checked += 1
    assert all(values[k]**2*3**e <= 1 for k,e in exp.items())
    assert min(erasure_slacks(values).values()) >= 0
    spectral = fractional_audit(values)
    assert not spectral["failures"]

    earlier = load_replay("collective-erasure-moment-gram","collective")
    squares = load_replay("erased-child-square-gram","child_square")
    rows = squares.audit(earlier, values)
    final = earlier.review(values)[-1]
    assert not final["failures"]
    assert all(not row["negative"] for row in rows)
    return dict(base_blocks=checked, widths=len(exp), cubic_quartic=5,
                fractional_bound_checks=spectral["checked"],
                child_square_principal_minors=sum(row["checked"] for row in rows),
                balanced_aggregate_principal_minors=15)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("width_exe")
    parser.add_argument("destination", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    destination = args.destination
    base = model()+other_constraints()
    blocks = base+extra_constraints()
    keys = sorted({k for _,_,forms in blocks for row in forms for k in row if k})
    exp = widths(args.width_exe,keys)
    if args.verify:
        saved = json.loads(destination.read_text())
        assigned = {(k,tuple(w)):Q(v) for (k,w),v in saved["assignment"]}
        assert len(assigned) == len(saved["assignment"]) and set(assigned) == set(keys)
        result = independent_replay(base,{():Q(1),**assigned},exp)
        assert result == saved["verified"]
        print(result)
        return
    old = json.loads((NESTED/"audit.json").read_text())["prior"]
    scalar = {node(c,0,d,0)[0] for c in cut_types() for d in (3,4)}
    boundary = EXP/"three-copy-positivity-bridge/boundary.json"
    fourier = {(k,tuple(w)) for (k,w),_ in json.loads(boundary.read_text())["assignment"]}
    pinned = {(k,tuple(w)):Q(v) for (k,w),v in old if (k,tuple(w)) in scalar|fourier}
    assert len(pinned) == 27
    report = dict(attempts=[])
    for fixed in (pinned,{}):
        trial, x = search(blocks,keys,exp,fixed)
        report["attempts"].append(dict(pins=len(fixed),**trial))
        Path(destination).write_text(json.dumps(report,indent=2)+"\n")
        print(report["attempts"][-1],flush=True)
        if x:
            report["verified"] = independent_replay(base,x,exp)
            report["assignment"] = [[k,str(x[k])] for k in keys]
            Path(destination).write_text(json.dumps(report,indent=2)+"\n")
            break


if __name__ == "__main__":
    main()
