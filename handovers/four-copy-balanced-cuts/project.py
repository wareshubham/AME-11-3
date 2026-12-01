"""Project exact four-copy equations onto the four balanced-cut trace moments."""
import argparse
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import json
import subprocess
import sys

from search import contract
from verify_four_copy_contractions import IntegerElimination, read_row


def moment(order, left, right):
    group = list(permutations(range(4)))
    cycle = tuple(list(range(1,order)) + [0] + list(range(order,4)))
    inverse = tuple(cycle.index(i) for i in range(4))
    word = [group.index(cycle)]*left + [group.index(inverse)]*right + [0]*(11-left-right)
    reduced, factor = contract(3,4,tuple(sorted(word)))
    if not reduced:
        return 0,factor
    copies, labels = reduced
    signature = 0
    for label in labels:
        signature = (signature << 5) | label
    return (copies << 56) | signature,factor


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generator",type=Path)
    parser.add_argument("--support",type=int,choices=(2,10),required=True)
    args=parser.parse_args()
    moments = {(order, left):moment(order,left,5) for order in (3,4) for left in (1,5)}
    keys = {v[0] for v in moments.values()} - {0}
    protected = {key:i for i,key in enumerate(sorted(keys),1)}
    elimination = IntegerElimination()
    count=0
    with subprocess.Popen([str(args.generator.resolve()),"11","3",str(args.support)],
                          stdout=subprocess.PIPE,text=True) as child:
        for line in child.stdout:
            row = read_row(line)
            elimination.add({protected.get(k,k):v for k,v in row.items()})
            count+=1
        if child.wait():
            raise RuntimeError("Incomplete generator stream")
    expected = {2:(21,1),10:(165690,49400)}
    if (count,len(elimination.pivots))!=expected[args.support]:
        raise ValueError("Count or rank disagrees with independent enumeration")
    rows=[row for lead,row in elimination.pivots.items() if lead in protected.values()]
    # Example common spectra (as moment laws): equal mixture of two laws,
    # one on +/-sqrt(1/3), one on {0,+1,-1}, each with the required
    # mean and second moment 1/3. At both cuts E[x^3]=2*mean/3, E[x^4]=2/9.
    m=243
    values={0:Fraction(1)}
    descriptions=[]
    for (order,left),(key,factor) in moments.items():
        dim=3*m if left==1 else m*m
        mean=Fraction(m,dim)
        normalized=2*mean/3 if order==3 else Fraction(2,9)
        column=protected.get(key,key)
        value=normalized*dim/(m**order*factor)
        if column in values and values[column]!=value:
            raise ValueError("Trial inconsistent on a shared column")
        values[column]=value
        descriptions.append(dict(order=order,left_sites=left,right_sites=5,column=column,
                                 trace_factor=str(factor),trial_value=str(value)))
    passes=all(sum(v*values[k] for k,v in row.items())==0 for row in rows)
    print(json.dumps(dict(support=args.support,backgrounds=count,rank=len(elimination.pivots),
                          moments=descriptions,projected_rows=rows,trial_passes=passes),indent=2))


if __name__=="__main__":
    main()
