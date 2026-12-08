"""Verify an exact PPT lift, including the original higher-copy constraints."""
import argparse
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from replay import HERE, EXP
from importlib.util import module_from_spec, spec_from_file_location

spec = spec_from_file_location('sector_replay', EXP/'joint-single-site-sectors/replay.py')
sector = module_from_spec(spec)
spec.loader.exec_module(sector)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('widths')
    p.add_argument('assignment',type=Path)
    p.add_argument('--sectors',action='store_true')
    args = p.parse_args()
    old = sector.old
    rows,base,initial,records = old.load_six()
    tail = json.loads((sector.THREE/'joint.json').read_text())['new_coordinates']
    order = initial + [(k,tuple(w)) for k,w in tail]
    shared = sorted((k,tuple(w)) for (k,w),x in json.loads((HERE/'boundary.json').read_text())['assignment'])
    order += sorted(set(shared)-set(order))
    assert len(order)==64947
    if args.sectors:
        source = old.ref.load(EXP/'six-copy-order-bounds/assignment.json.gz',base)
        sites = list(sector.records(base,source))
        order += sorted({k for _,nodes in sites for k,e in nodes if k}-set(order))
        assert len(order)==64990 and len(sites)==1980
    values = old.ref.load(args.assignment,order)
    report = old.verify_six(rows,base,order,records,values,args.widths)
    if args.sectors:
        slacks = []
        for _,nodes in sites:
            g,h,d,t = [values.get(k,0)/Q(3**e) for k,e in nodes]
            slacks.extend((1+Q(s,3))*(d+s*t)-(g+s*h)**2 for s in (-1,1))
        assert len(slacks)==3960 and min(slacks)>=0
        report['signed_sector_determinants'] = len(slacks)
        report['collective'] = sector.collective(sites,values)
        assert report['collective']['cuts']==180 and not report['collective']['failures']
    spectrum = old.spectrum(11)
    partitions = 0
    for sizes in combinations_with_replacement(range(12),3):
        if sum(sizes)!=11:
            continue
        prof, M = old.fourier_form(sizes,spectrum)
        nodes = [old.terminal(sizes,t) for t in prof]
        v = [values.get(k,0)/Q(3**e) for k,e in nodes]
        bound = Q(1,3**min(11,2*(11-max(sizes))))
        assert old.gap(M,v,bound)>=0
        partitions += 1
    assert partitions==16
    report['earlier_boundary_partitions'] = partitions
    with TemporaryDirectory() as temp:
        path = Path(temp)/'actual-shared-moments.json'
        path.write_text(json.dumps({'assignment':[[k,str(values.get(k,0))] for k in shared]}))
        run = subprocess.run([sys.executable,'-B',str(HERE/'replay.py'),args.widths,'--boundary',str(path)],
                             capture_output=True,text=True,check=True)
        report['positivity'] = json.loads(run.stdout)
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
