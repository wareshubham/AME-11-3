"""Check the full shared-center split lift at the latest exact pins."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]


def load(name, path):
    spec = spec_from_file_location(name, EXP / path)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


audit = load("audit", "joint-fourier-pinned-split-audit/run.py")
box_fit = load("box_fit", "joint-ppt-equations-splits/run.py")
full = audit.joint.full
earlier, search, split = audit.earlier, audit.search, audit.split
projection = earlier.projection


def envelope(rows, cones, signs, pins, powers, origins, closure_sources):
    upper = {k: projection.rational_radius(e) for k, e in powers.items()} | pins
    lower = {k: Q(0) if k in signs else -v for k, v in upper.items()} | pins
    sources = {}

    def verify_cap(key):
        if key in pins:
            return dict(value=str(pins[key]), pinned=True)
        exponent = projection.independent_width(key)
        assert exponent == powers[key]
        return dict(value=str(upper[key]), width_exponent=exponent)

    def verify_gram(edge, h):
        z, a, b = edge
        assert z in pins
        raw = earlier.verify.old
        label = (z, a, b, h)
        if label in origins:
            mask = origins[label]
            side = {i for i in range(2*z[0]) if mask >> i & 1}
            left, e = raw.prior.double(z, side)
            right, f = raw.prior.double(z, set(range(2*z[0]))-side)
            assert sorted((left, right)) == [a,b] and e+f == h
            return dict(center=z, center_value=str(pins[z]), split=sorted(side), exponent=h,
                        raw_diagonals=[(left, e), (right, f)])
        key = closure_sources[label]
        cut = raw.ref.find_cut(key)
        e, n = next((e,n) for t,e,n in raw.ref.closure_terms(key,cut) if t == z and -2*e-n == h)
        return dict(center=z, center_value=str(pins[z]), reflection=key, cut=cut,
                    splice=e, identity_pairs=n, exponent=h)

    for edge, h in cones.items():
        z, a, b = edge
        if not pins.get(z):
            continue
        target = Q(3)**h*pins[z]**2
        if upper[a]*upper[b] < target:
            if (z,a,b,h) not in origins and (z,a,b,h) not in closure_sources:
                for side,(l,e),(r,f) in audit.joint.full.prev.raw_splits(z):
                    if sorted((l,r)) == [a,b] and e+f == h:
                        origins[z,a,b,h] = sum(1 << i for i in side)
                        break
            proof = verify_gram(edge, h)
            return dict(width_obstruction=dict(gram=proof, caps=[verify_cap(a), verify_cap(b)],
                                               gap=str(target-upper[a]*upper[b])))
        for k, other in ((a,b),(b,a)):
            bound = target/upper[other]
            if bound > lower[k]:
                lower[k] = bound
                sources[k] = edge,h,other
    exclusions = []
    for i,row in enumerate(rows):
        for sign in (1,-1):
            gap = sum(sign*c*(lower[k] if sign*c>0 else upper[k]) for k,c in row.items())
            if gap > 0:
                exclusions.append((len(row),i,sign,gap))
    stats = dict(tightened_diagonals=len(sources), excluded_row_occurrences=len(exclusions))
    if not exclusions:
        return stats

    _, selected, sign, gap = min(exclusions)
    raw = earlier.verify.old
    indexed = ((i,bg,b,r) for i,(bg,b) in enumerate(islice(raw.prior.backgrounds(113006),30000))
               if (r:=raw.prior.relation(bg,b)))
    i,bg,b,row = next(islice(indexed,selected,None))
    assert projection.independent_row(bg,b) == row == rows[selected]
    terms = []
    for k,c in sorted(row.items()):
        c *= sign
        if k in pins or c < 0:
            value, proof = upper[k], verify_cap(k)
        elif k in sources:
            edge,h,partner = sources[k]
            z,a,d = edge
            if (z,a,d,h) not in origins and (z,a,d,h) not in closure_sources:
                matching = next(side for side,(l,e),(r,f) in full.prev.raw_splits(z)
                                if sorted((l,r))==[a,d] and e+f==h)
                origins[z,a,d,h] = sum(1 << j for j in matching)
            value = lower[k]
            proof = dict(gram=verify_gram(edge,h), partner=partner, cap=verify_cap(partner))
            assert value == Q(3)**h*pins[z]**2/Q(proof["cap"]["value"])
        elif k in signs:
            value, proof = Q(0), {"diagonal_nonnegative": True}
            raw_ref = raw.ref
            cut = raw_ref.find_cut(k)
            if cut:
                proof["reflection"] = cut
            else:
                label = next(label for label in origins if k in label[1:3])
                proof["gram"] = verify_gram(label[:3],label[3])
        else:
            value, proof = -upper[k], verify_cap(k)
        terms.append(dict(key=k, coefficient=str(c), lower_contribution_value=str(value), proof=proof))
    assert sum(Q(t["coefficient"])*Q(t["lower_contribution_value"]) for t in terms)==gap>0
    stats["row_obstruction"] = dict(sample_index_zero_based=i,background=bg,tail=b,
                                    orientation=sign,gap=str(gap),terms=terms)
    return stats


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mirrors")
    parser.add_argument("widths")
    parser.add_argument("report", type=Path)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--resume-box-report", type=Path)
    args = parser.parse_args()
    saved = json.loads((EXP / "joint-fourier-all-supported-splits/result.json").read_text())
    pins = {():Q(1), **{(k,tuple(w)):Q(v) for (k,w),v in saved["assignment"]}}
    rows,base,_,closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP / "six-copy-order-bounds/assignment.json.gz",base)
    old = split.ref.load_assignment(EXP / "six-copy-reflection/assignment.json.gz",base)
    sampled,_,_ = split.collect(base,original,old)
    cones,signs = split.full_model(sampled,closures)
    sampled_cones = cones.copy()
    closure_sources = {(z,(),k,-2*e-n):k for k,cs in closures.items() for z,e,n in cs}
    origins = {}
    expanded = {}
    count = 0
    for z in sorted(set(pins)-{()}):
        for mask,(a,e),(b,f) in split.splits(z):
            edge = (z,*sorted((a,b)))
            h = e+f
            expanded[edge] = max(h,expanded.get(edge,h))
            origins[z,*edge[1:],h] = mask
            signs.update((a,b))
            count += 1
    assert count == 126422 and all(pins[k]>=0 for k in signs & pins.keys())
    for edge,h in expanded.items():
        cones[edge] = max(h,cones.get(edge,h))
    keys = sorted((set(base)|set(pins)|signs)-{()})
    powers = projection.read_widths(args.widths,keys)
    bound = envelope(rows,cones,signs,pins,powers,origins,closure_sources)

    def replay(point):
        result = full.independent(point,keys,pins,args.widths,False)
        assert box_fit.replay(point,keys,pins,rows,powers)["split_grams"]==count
        result["shared_center_splits"] = count
        return result

    if args.verify:
        report = json.loads(args.report.read_text())
        assert json.loads(json.dumps(bound)) == report["outward"]
        if "excluded_row_occurrences" in bound and not bound["excluded_row_occurrences"]:
            assert full.outward_audit(rows,cones,signs,pins,powers) == bound
        if "replay" in report:
            assert replay(earlier.read_values(args.witness,keys)) == report["replay"]
        print("Exact expanded split lift certificate replayed",flush=True)
        return

    report = dict(seed=113006,pins=len(pins)-1,coordinates=len(keys),split_occurrences=count,
                  distinct_expanded_splits=len(expanded),outward=bound,attempts=[])
    def save():
        args.report.write_text(json.dumps(report,indent=2)+"\n")

    save()
    print({k:v for k,v in bound.items() if not k.endswith("obstruction")},flush=True)
    if any(k.endswith("obstruction") for k in bound):
        return
    free = sorted(set(keys)-pins.keys())
    inward = {k:projection.rational_radius(powers[k],False) for k in free}
    lower = box_fit.box(expanded,pins,inward)
    for key in signs-pins.keys():
        lower.setdefault(key,Q(0))
    if args.resume_box_report:
        prior = json.loads(args.resume_box_report.read_text())
        assert prior["outward"] == report["outward"] and len(prior["attempts"]) == 1
        report["attempts"] = prior["attempts"]
        report["interrupted_polygon"] = "HiGHS raised MemoryError: std::bad_alloc in the direct expanded polygon."
        point = None
    else:
        point, status = box_fit.fit_box(rows,free,powers,cones,signs,pins,lower)
        report["attempts"].append(dict(method="box",**status))
        save()
        print(report["attempts"][-1],flush=True)
    if point is None:
        needed = {edge:h for edge,h in sampled_cones.items() if not set(edge)<=pins.keys()}
        # The box already guarantees every shared-center Gram. Keep its
        # lower bounds and apply the polygon only to the ordinary sampled cones.
        linear = [({k:Q(-1)},v) for k,v in sorted(lower.items()) if v>0]
        try:
            point,status = search.solve("secants",rows,needed,signs,keys,powers,pins,
                                        set(pins)-{()}, {}, [],linear)
        except MemoryError as error:
            point,status = None,dict(status="MemoryError: "+str(error))
        report["attempts"].append(dict(method="sampled_polygon_with_expanded_box",**status))
        save()
        print(report["attempts"][-1],flush=True)
    if point is not None:
        report["replay"] = replay(point)
        search.lift.save(args.witness,keys,point)
        save()


if __name__ == "__main__":
    main()
