"""Lift the two-sample assignment through its supported three-site projections."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("expanded", EXP / "joint-fourier-expanded-split-lift/run.py")
old = module_from_spec(spec)
spec.loader.exec_module(old)
split, search, earlier = old.split, old.search, old.earlier
spec = spec_from_file_location("adaptive", EXP / "joint-expanded-adaptive-signed-recovery/run.py")
adaptive = module_from_spec(spec)
spec.loader.exec_module(adaptive)
two = old.audit.joint.two


spec = spec_from_file_location("two_site_fit", EXP / "joint-expanded-split-two-site/run.py")
fit = module_from_spec(spec)
spec.loader.exec_module(fit)
spec = spec_from_file_location("heldout_width", EXP / "joint-heldout-width-lift/run.py")
heldout = module_from_spec(spec)
spec.loader.exec_module(heldout)


spec = spec_from_file_location("previous", EXP / "joint-heldout-positivity-lift/run.py")
previous = module_from_spec(spec)
spec.loader.exec_module(previous)
from collections import Counter
from itertools import combinations

PAIRS = list(combinations(range(11),2))
TRIPLES = list(combinations(range(11),3))


def triple_projection_groups(cases, groups, known, independent=False):
    """Extend the degree-two groups using only present triple diagrams."""
    labels = [(z,pair) for z in dict.fromkeys(nodes[0][0] for _,nodes in cases)
              for pair in combinations(range(z[0]),2)]
    fast = two.joint.audit.exchanged
    raw = two.independent.sector
    projections = []
    available = 0
    for (nodes,diagonal),(center,pair) in zip(groups,labels,strict=True):
        assert nodes[0][0] == center
        k,word = center
        a,b = pair
        if independent:
            permutations = raw.group(k)[0]
            network = [permutations[i] for i in word]
        lower = dict(zip([(),*((i,) for i in range(11)),*PAIRS],nodes,strict=True))
        terms = two.joint.centered_forms(nodes[0],nodes[1:12],nodes[12:])
        triples = {}
        for sites in TRIPLES:
            if independent:
                swapped = [tuple(p[b if j==a else a if j==b else j] for j in range(k))
                           if i in sites else p for i,p in enumerate(network)]
                key,e = raw.reduce(tuple(sorted(swapped)))
            else:
                key,e = fast(k,word,sites,a,b)
            if key not in known:
                continue
            available += 1
            coefficients = Counter({key:Q(3)**(-e)})
            for size in range(3):
                for subset in combinations(sites,size):
                    term,f = lower[subset]
                    coefficients[term] += Q(-1,3)**(3-size)*Q(3)**(-f)
            triples[sites] = (tuple(sorted((k,v) for k,v in coefficients.items() if v)),Q(9,8)**3)
        for i in range(11):
            projection = terms + [term for sites,term in triples.items() if i in sites]
            projections.append((diagonal,projection))
    assert len(projections)==1980 and available==27546
    return projections


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("report",type=Path)
    p.add_argument("witness",type=Path)
    p.add_argument("--verify",action="store_true")
    args = p.parse_args()
    archive = json.loads((EXP / "joint-fourier-all-supported-splits/result.json").read_text())
    pins = {():Q(1), **{(k,tuple(w)):Q(v) for (k,w),v in archive["assignment"]}}
    training,base,_,closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP / "six-copy-order-bounds/assignment.json.gz",base)
    prior = split.ref.load_assignment(EXP / "six-copy-reflection/assignment.json.gz",base)
    blocks,_,_ = split.collect(base,original,prior)
    sampled,signs = split.full_model(blocks,closures)
    expanded,count = old.box_fit.specifications(pins)
    assert count == 126422
    signs |= {k for _,a,b in expanded for k in (a,b)}
    previous_keys = sorted((set(base)|set(pins)|signs)-{()})
    assert len(previous_keys) == 76444
    centers = {k:list(islice((z for z in base if z[0]==k and original.get(z,0)),20))
               for k in (3,4)}
    cases = list(search.raw_cases(centers))
    assert len(cases) == 1980
    sectors = sorted({nodes for _,nodes in cases})
    signed_keys = earlier.keys_for(base,pins,signs,cases)
    assert len(signed_keys) == 76487
    keys,groups = two.keys_and_forms(cases,signed_keys)
    raw_cases = list(earlier.verify.records(base,original))
    raw_groups = two.independent.all_pairs(raw_cases)
    assert len(groups)==len(raw_groups)==180
    assert set(keys)==set(signed_keys)|{k for nodes,_ in raw_groups for k,_ in nodes if k}
    anchor_keys = keys
    assert len(anchor_keys)==76547
    fresh = [(i,bg,tail,row)
             for i,(bg,tail) in enumerate(islice(heldout.core.backgrounds(113007),30000),30001)
             if (row:=heldout.core.relation(bg,tail))]
    assert len(training)==5940 and len(fresh)==6567
    rows = training+[row for _,_,_,row in fresh]
    fresh_keys = {k for _,_,_,row in fresh for k in row if k}
    prior_keys = sorted(set(anchor_keys) | fresh_keys)
    assert len(prior_keys)==143972
    new_splits,new_closures = previous.additional_constraints(fresh_keys,base,pins,blocks,expanded,args.mirrors)
    new_cones,new_signs = split.full_model({},new_closures)
    for edge,h in new_splits:
        new_cones[edge] = max(h,new_cones.get(edge,h))
        new_signs.update(edge[1:])
    signs |= new_signs
    for edge,h in new_cones.items():
        sampled[edge] = max(h,sampled.get(edge,h))
    keys = sorted((set(prior_keys)|signs|{k for edge in new_cones for k in edge})-{()})
    assert len(keys)==144214
    incumbent = earlier.read_values(EXP / "joint-heldout-positivity-lift/assignment.json.gz",keys)
    stars = triple_projection_groups(raw_cases,raw_groups,set(keys)|{()})
    baseline_failures,baseline_gap = two.joint.propose(incumbent,stars,[],Q(0))
    assert baseline_failures==380
    assert all(incumbent.get(k,0)==v for k,v in pins.items())
    baseline = old.audit.joint.raw_baseline(raw_groups,raw_cases,incumbent,set(keys)|{()})
    powers = earlier.projection.read_widths(args.widths,keys)
    outcomes = json.loads((EXP / "joint-expanded-adaptive-signed-recovery/result.json").read_text())
    selected = {tuple(((k,tuple(w)),e) if k else ((),e) for (k,w),e in item["nodes"])
                for item in outcomes["attempts"][0]["remaining_sectors"]}
    assert len(selected)==1 and selected <= set(sectors)

    def replay(point):
        result = old.full.independent(point,keys,pins,args.widths,True)
        check = old.box_fit.replay(point,keys,pins,training,powers)
        assert check["split_grams"] == count
        entries = [[i,str(point[k])] for i,k in enumerate(keys) if point.get(k)]
        extra = heldout.verify_completion(pins,fresh,keys,powers,entries)
        raw_stars = triple_projection_groups(raw_cases,raw_groups,set(keys)|{()},independent=True)
        failures,minimum = two.joint.propose(point,raw_stars,[],Q(0))
        assert not failures
        return dict(result,shared_center_splits=count,projection_grams=len(raw_groups),
                    three_site_projections=len(raw_stars), minimum_three_site_slack=minimum,
                    heldout_rows=30000,heldout_nonempty=len(fresh),heldout_replay=extra,
                    new_positivity=previous.replay_additional(point,new_splits,new_closures),
                    minimum_projection_slacks=two.independent.exact_projections(raw_groups,point))

    if args.verify:
        report = json.loads(args.report.read_text())
        assert json.loads(json.dumps(baseline)) == report["baseline"]
        assert baseline_failures == report["baseline_three_site_failures"]
        if "replay" in report:
            assert json.loads(json.dumps(replay(earlier.read_values(args.witness,keys)))) == report["replay"]
        print("Exact three-site lift replay completed",flush=True)
        return

    report = dict(seeds=[113006,113007],coordinates=len(keys),pins=len(pins)-1,
                  sampled_occurrences=60000,nonempty_rows=len(rows),
                  baseline_three_site_failures=baseline_failures,
                  baseline_three_site_slack=baseline_gap,baseline=baseline)
    def save():
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    save()
    inward = {k:earlier.projection.rational_radius(powers[k],False) for k in keys if k not in pins}
    floors = old.box_fit.box(expanded,pins,inward)
    cones = sampled.copy()
    for edge,h in expanded.items():
        cones[edge] = max(h,cones.get(edge,h))
    cuts = []
    padding = Q(1,25)
    two.joint.propose(incumbent,stars,cuts,padding)
    anchor = {k for _,terms in stars for form,_ in terms for k,_ in form if k}
    anchor.update(k for (k,_),_ in stars if k)
    forced = {z for z,a,b in sampled if (a in pins and not pins[a]) or (b in pins and not pins[b])}
    assert all(not pins.get(k,0) for k in forced)
    rows.extend({k:Q(1)} for k in sorted(forced-pins.keys()))
    # Remove only cones with a fixed zero diagonal. Their center is fixed by
    # the exact row above, and diagonal signs remain in the coordinate bounds.
    polygon = {edge:h for edge,h in sampled.items()
               if not any(k in pins and not pins[k] for k in edge[1:])}
    report["forced_zero_centers"] = len(forced)
    constrained = set(pins) | {k for row in rows for k in row}
    constrained |= {edge[0] for edge in cones}
    constrained |= {k for _,nodes in cases for k,_ in nodes} | anchor
    movable = signs-constrained-{()}
    report["attempts"] = []
    for call in range(5):
        result,free,steps,bounds = fit.propose(rows,polygon,signs,keys,powers,pins,floors,
                                               sectors,incumbent,selected,cuts,anchor)
        attempt = dict(call=call+1,solver=result.message,projection_cuts=len(cuts),
                       cushioned_sectors=len(selected))
        report["attempts"].append(attempt)
        if not result.success:
            break
        attempt["buffer"] = float(result.x[len(free)])
        point,attempt["recovery"],failures,failed_cones = previous.recover(rows,cones,signs,powers,pins,result,
                                                               free,steps,bounds,cases,movable)
        if point is None:
            selected.update(nodes for nodes,_,_ in failures)
            save()
            if failed_cones:
                attempt["failed_cones"] = [list(edge) for edge in failed_cones]
                for edge in failed_cones:
                    for form,constant in search.previous_conditions(
                            {edge:cones[edge]},powers,pins,steps):
                        free_scales = [abs(c)*steps[k] for k,c in form.items() if k not in pins and c]
                        if free_scales:
                            cuts.append((form,constant+max(free_scales)/100000))
                save()
            if not (failures or failed_cones):
                break
            continue
        failed,worst = two.joint.propose(point,stars,cuts,padding)
        attempt.update(failed_projections=failed,worst_projection_slack=worst)
        save()
        print({k:v for k,v in attempt.items() if k!="worst_projection_slack"},flush=True)
        if not failed:
            report["replay"] = replay(point)
            search.lift.save(args.witness,keys,point)
            break
        incumbent = point
    save()
    print(report,flush=True)


if __name__ == "__main__":
    main()
