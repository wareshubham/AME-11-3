"""Audit the joint profile purity inequality on a pinned rational witness."""
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from four_copy_profile_effects import DENOMINATOR, profile_blocks, conditioned_model, read_weights
from four_copy_overlap_grams import is_psd


def satisfies(gram, traces, rank, probabilities):
    offset = [p - t/rank for p,t in zip(probabilities,traces)]
    return is_psd([[(1-Q(1,rank))*(entry-traces[i]*traces[j]/rank) - offset[i]*offset[j]
                    for j,entry in enumerate(row)] for i,row in enumerate(gram)])


def main():
    gram = [[Q(1),Q(0)],[Q(0),Q(1)]]
    for p,expected in [([Q(1),Q(0)],True),([Q(1,2)]*2,True),([Q(2),Q(-1)],False)]:
        assert satisfies(gram,[Q(1),Q(1)],2,p) == expected
    weights = read_weights(Path(sys.argv[1]))
    counts,*_ = conditioned_model()
    seen=set()
    tested=failed=skipped=0
    for profile,labels,raw,traces,rank in profile_blocks(counts):
        indices=[i for cell in labels for i in cell]
        assert len(set(indices))==len(indices) and seen.isdisjoint(indices)
        seen.update(indices)
        masses=[sum((weights.get(i,Q(0)) for i in cell),Q(0)) for cell in labels]
        mass=sum(masses)
        if not mass:
            skipped+=1
            continue
        gram=[[Q(x,DENOMINATOR) for x in row] for row in raw]
        passed=satisfies(gram,traces,rank,[x/mass for x in masses])
        tested+=1
        failed+=int(not passed)
        print(json.dumps(dict(profile=profile,rank=rank,passed=passed)),flush=True)
    assert len(seen)==len(counts) and set(weights)<=seen and sum(weights.values())==1
    assert tested+skipped==340
    print(json.dumps(dict(complete=True,tested=tested,failed=failed,zero_mass=skipped)))


if __name__=="__main__":
    main()
