"""Backtrack rational degree-four trials that fail to improve."""
import argparse
from collections import Counter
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
spec = spec_from_file_location("three_site", EXP / "joint-three-site-star-lift/run.py")
three_site = module_from_spec(spec)
spec.loader.exec_module(three_site)
triple_projection_groups = three_site.triple_projection_groups


spec = spec_from_file_location("coupled", EXP / "joint-disjoint-triple-audit/run.py")
coupled = module_from_spec(spec)
spec.loader.exec_module(coupled)


spec = spec_from_file_location("earlier_fit", EXP / "joint-disjoint-triple-lift/run.py")
earlier_fit = module_from_spec(spec)
spec.loader.exec_module(earlier_fit)


spec = spec_from_file_location("full_triples", EXP / "joint-all-triple-overlap-lift/run.py")
full_triples = module_from_spec(spec)
spec.loader.exec_module(full_triples)
coupled_groups = full_triples.coupled_groups
evaluate_coupled = full_triples.evaluate_coupled
spec = spec_from_file_location("four_site", EXP / "joint-four-site-swap-audit/run.py")
four_site = module_from_spec(spec)
spec.loader.exec_module(four_site)
LEAST_EIGENVALUE,_ = four_site.lower_eigenvalue()


spec = spec_from_file_location("degree_four", EXP / "joint-four-site-swap-lift/run.py")
degree_four = module_from_spec(spec)
spec.loader.exec_module(degree_four)
four_site_groups = degree_four.four_site_groups
evaluate_four = degree_four.evaluate_four


spec = spec_from_file_location("guarded", EXP / "joint-four-site-guarded-refinement/run.py")
guarded = module_from_spec(spec)
spec.loader.exec_module(guarded)
initial_triple_guards = guarded.initial_triple_guards


spec = spec_from_file_location("retracted", EXP / "joint-four-site-retracted-fit/run.py")
retracted = module_from_spec(spec)
spec.loader.exec_module(retracted)
retract = retracted.retract


def degree_four_supports(point, panels, *, seed_all=False):
    cuts = []
    failures = unclassified = 0
    minimum = None
    for diagonal_node, diagrams in panels:
        overlaps = {sites: search.value(point, node) for sites, node in diagrams.items()}
        diagonal = search.value(point, diagonal_node)
        low, high, sites, weights = four_site.compare(overlaps, diagonal, LEAST_EIGENVALUE)
        minimum = low if minimum is None else min(minimum, low)
        failures += high < 0
        unclassified += low < 0 <= high
        if not seed_all and low >= 0 and low >= diagonal/128:
            continue
        key, exponent = diagonal_node
        coefficients = Counter({key: -Q(3)**(-exponent)})
        for subset, weight in zip(sites, weights, strict=True):
            key, exponent = diagrams[subset]
            coefficients[key] += Q(2*weight, four_site.DENOMINATOR) * Q(3)**(-exponent)
        form = {k: c for k, c in coefficients.items() if c}
        dot = sum(c * point.get(k, 0) for k, c in form.items())
        cushion = max(Q(1, 2**80), min(diagonal/4, -low/2)) if low < 0 else low/2
        cuts.append((form, -high-dot+cushion))
    return cuts, failures, unclassified, str(minimum)


def backtrack(incumbent, target, panels, lower_panels, best_rank):
    keys = incumbent.keys() | target.keys()
    trials = []
    for weight in (Q(1, 2), Q(1, 4)):
        point = {k: (1-weight)*incumbent.get(k,0) + weight*target.get(k,0) for k in keys}
        failed, unknown, worst = evaluate_four(point, panels)
        rank = failed+unknown, -Q(worst)
        trial = dict(weight=str(weight), failed_degree_four=failed,
                     unclassified_degree_four=unknown, minimum_degree_four_slack=worst)
        trials.append(trial)
        if rank < best_rank:
            bad, unclear, _ = evaluate_coupled(point, lower_panels)
            trial["failed_or_unclassified_triples"] = bad+unclear
            if not (bad or unclear):
                return point, weight, rank, trials
    return None, Q(0), best_rank, trials


def seeded_edges():
    edges = set(earlier_fit.seeded_edges())
    report = json.loads((EXP / "joint-disjoint-triple-lift/result.json").read_text())
    for attempt in report["attempts"]:
        for edge in attempt.get("failed_cones",[]):
            edges.add(tuple((term[0],tuple(term[1])) if term else () for term in edge))
    return sorted(edges)


cushion_cones = earlier_fit.cushion_cones


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mirrors")
    p.add_argument("widths")
    p.add_argument("report",type=Path)
    p.add_argument("witness",type=Path)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--verify",action="store_true")
    mode.add_argument("--record-replay",action="store_true")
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
    known = set(keys)|{()}
    lower_panels = coupled_groups(raw_cases,raw_groups)
    keys = sorted((set(keys)|{k for _,d in lower_panels for k,_ in d.values()})-{()})
    assert len(keys)==144293
    incumbent = earlier.read_values(EXP / "joint-four-site-deficit-padding/assignment.json.gz",keys)
    panels = four_site_groups(raw_cases,lower_panels,set(keys)|{()})
    four_guards,baseline_failures,unknown,baseline_gap = degree_four_supports(incumbent, panels, seed_all=True)
    assert len(four_guards)==180 and baseline_failures==4 and not unknown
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
        raw_stars = triple_projection_groups(raw_cases,raw_groups,known,independent=True)
        failures,minimum = two.joint.propose(point,raw_stars,[],Q(0))
        raw_panels = coupled_groups(raw_cases,raw_groups,independent=True)
        bad_coupled,unknown,least = evaluate_coupled(point,raw_panels)
        assert not bad_coupled and not unknown
        raw_four = four_site_groups(raw_cases,raw_panels,set(keys)|{()},independent=True)
        bad_four,unknown_four,min_four = evaluate_four(point,raw_four)
        return dict(result,shared_center_splits=count,projection_grams=len(raw_groups),
                    coupled_projections=len(raw_panels),triple_occurrences=29700,failed_coupled=bad_coupled,
                    unclassified_coupled=unknown,minimum_certified_coupled_slack=least,
                    degree_four_projections=len(raw_four),failed_degree_four=bad_four,
                    unclassified_degree_four=unknown_four,minimum_degree_four_slack=min_four,
                    three_site_projections=len(raw_stars), failed_three_site_projections=failures,
                    minimum_three_site_slack=minimum,
                    heldout_rows=30000,heldout_nonempty=len(fresh),heldout_replay=extra,
                    new_positivity=previous.replay_additional(point,new_splits,new_closures),
                    minimum_projection_slacks=two.independent.exact_projections(raw_groups,point))

    if args.verify or args.record_replay:
        report = json.loads(args.report.read_text())
        assert json.loads(json.dumps(baseline)) == report["baseline"]
        assert baseline_failures == report["baseline_degree_four_failures"]
        checked = json.loads(json.dumps(replay(earlier.read_values(args.witness,keys))))
        if args.record_replay:
            assert "replay" not in report
            assert not checked["failed_three_site_projections"]
            report["best_failed_or_unclassified_projections"] = (checked["failed_degree_four"]
                                                                +checked["unclassified_degree_four"])
            report["replay"] = checked
            args.report.write_text(json.dumps(report,indent=2)+"\n")
        else:
            assert checked == report["replay"]
        print("Exact backtracked degree-four replay completed",flush=True)
        return

    report = dict(seeds=[113006,113007],coordinates=len(keys),pins=len(pins)-1,
                  sampled_occurrences=60000,nonempty_rows=len(rows),
                  baseline_degree_four_failures=baseline_failures,
                  baseline_degree_four_slack=baseline_gap,baseline=baseline)
    def save():
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    save()
    inward = {k:earlier.projection.rational_radius(powers[k],False) for k in keys if k not in pins}
    floors = old.box_fit.box(expanded,pins,inward)
    cones = sampled.copy()
    for edge,h in expanded.items():
        cones[edge] = max(h,cones.get(edge,h))
    cuts = initial_triple_guards(incumbent,lower_panels)
    report["initial_degree_three_guards"] = len(cuts)
    cuts.extend(four_guards)
    report["initial_degree_four_guards"] = len(four_guards)
    anchor = {k for d,diagrams in panels for k,_ in [d,*diagrams.values()] if k}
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
    initial_edges = seeded_edges()
    steps = {k:Q(1,3**(powers[k]//2)) for k in keys if k not in pins}
    cuts.extend(cushion_cones(initial_edges,cones,powers,pins,steps))
    report["initial_cushioned_cones"] = len(initial_edges)
    report["attempts"] = []
    best = None
    best_rank = baseline_failures,-Q(baseline_gap)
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
                cuts.extend(cushion_cones(failed_cones,cones,powers,pins,steps))
                save()
            if not (failures or failed_cones):
                break
            continue
        trial_cuts, failed, unknown, worst = degree_four_supports(point, panels)
        cuts.extend(trial_cuts)
        old_bad, old_unknown, _ = evaluate_coupled(point,lower_panels,cuts)
        attempt.update(failed_or_unclassified_triples=old_bad+old_unknown,
                       unclassified_projections=unknown, failed_projections=failed,
                       worst_projection_slack=worst)
        save()

        weight = Q(1)
        if old_bad or old_unknown:
            point, weight, attempt["retraction_bracket"] = retract(incumbent,point,lower_panels)
            if weight:
                failed, unknown, worst = evaluate_four(point,panels)
        attempt["accepted_trial_weight"] = str(weight)
        if weight:
            rank = failed+unknown,-Q(worst)
            attempt.update(trial_failed_or_unclassified_degree_four=rank[0],
                           trial_minimum_degree_four_slack=worst)
            if rank >= best_rank:
                point, fraction, rank, trials = backtrack(incumbent, point, panels, lower_panels, best_rank)
                attempt["backtracking"] = trials
                weight *= fraction
            if point is not None:
                legacy_failures,_ = two.joint.propose(point,groups,[],Q(0))
                attempt["trial_failed_two_site_projections"] = legacy_failures
                if not legacy_failures and rank < best_rank:
                    incumbent = best = point
                    best_rank = rank
                    attempt["retained_weight"] = str(weight)
                    report["best_failed_or_unclassified_projections"] = rank[0]
                    search.lift.save(args.witness,keys,best)
        save()
        print({k:v for k,v in attempt.items() if k not in
               ("worst_projection_slack","trial_minimum_degree_four_slack")},flush=True)
        if best_rank[0] == 0:
            break
    if best is not None:
        report["replay"] = replay(best)
        assert report["replay"]["failed_degree_four"]+report["replay"]["unclassified_degree_four"]==best_rank[0]
    save()
    print(report,flush=True)


if __name__ == "__main__":
    main()
