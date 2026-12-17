"""Join both equation samples to the expanded split and reflection lift."""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
import json
from pathlib import Path

EXP = Path(__file__).resolve().parents[1]


def load(name, path):
    spec = spec_from_file_location(name, EXP / path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


buffered = load("buffered", "joint-expanded-split-buffered-recovery/run.py")
heldout = load("heldout", "joint-heldout-width-lift/run.py")
old, split, earlier = buffered.old, buffered.split, buffered.earlier


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mirrors")
    parser.add_argument("widths")
    parser.add_argument("report", type=Path)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    archive = json.loads((EXP / "joint-fourier-all-supported-splits/result.json").read_text())
    pins = {(): Q(1), **{(k,tuple(w)): Q(v) for (k,w),v in archive["assignment"]}}
    training, base, _, closures = split.ref.get_problem(args.mirrors)
    original = split.ref.load_assignment(EXP / "six-copy-order-bounds/assignment.json.gz", base)
    prior = split.ref.load_assignment(EXP / "six-copy-reflection/assignment.json.gz", base)
    blocks, _, _ = split.collect(base, original, prior)
    sampled, signs = split.full_model(blocks, closures)
    expanded, count = old.box_fit.specifications(pins)
    assert count == 126422
    signs.update(k for _,a,b in expanded for k in (a,b))
    fresh = [(i,bg,tail,row)
             for i,(bg,tail) in enumerate(islice(heldout.core.backgrounds(113007),30000),30001)
             if (row:=heldout.core.relation(bg,tail))]
    assert len(training)==5940 and len(fresh)==6567
    rows = training + [r for _,_,_,r in fresh]
    keys = sorted((set(base) | pins.keys() | signs | {k for _,_,_,r in fresh for k in r})-{()})
    powers = earlier.projection.read_widths(args.widths,keys)

    def replay(point):
        result = old.full.independent(point,keys,pins,args.widths,False)
        assert old.box_fit.replay(point,keys,pins,training,powers)["split_grams"] == count
        entries = [[i,str(point[k])] for i,k in enumerate(keys) if point.get(k)]
        heldout_result = heldout.verify_completion(pins,fresh,keys,powers,entries)
        return dict(original_sample=result, shared_center_splits=count, heldout_rows=30000,
                    heldout_nonempty=len(fresh), heldout_replay=heldout_result)

    if args.verify:
        report = json.loads(args.report.read_text())
        if "replay" in report:
            assert replay(earlier.read_values(args.witness,keys)) == report["replay"]
        else:
            assert report["coordinates"] == len(keys)
            assert report["nonempty_rows"] == len(rows)
        print("Exact combined split and equation replay completed",flush=True)
        return

    report = dict(seeds=[113006,113007],coordinates=len(keys),pins=len(pins)-1,
                  sampled_occurrences=60000,nonempty_rows=len(rows))
    def save():
        args.report.write_text(json.dumps(report,indent=2)+"\n")

    save()
    inward = {k:earlier.projection.rational_radius(powers[k],False) for k in keys if k not in pins}
    floors = old.box_fit.box(expanded,pins,inward)
    result,free,steps,bounds = buffered.propose(rows,sampled,signs,keys,powers,pins,floors)
    report["solver"] = result.message
    if result.success:
        report["buffer"] = float(result.x[-1])
        save()
        cones = sampled.copy()
        for edge,h in expanded.items():
            cones[edge] = max(h,cones.get(edge,h))
        point,report["recovery"] = buffered.recover(rows,cones,signs,powers,pins,
                                                  result,free,steps,bounds)
        save()
        if point is not None:
            report["replay"] = replay(point)
            buffered.search.lift.save(args.witness,keys,point)
    save()
    print(report,flush=True)


if __name__ == "__main__":
    main()
