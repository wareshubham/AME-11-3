"""Test old six-copy constraints on the three-copy PPT and Fourier coordinates."""
import argparse
from fractions import Fraction as Q
from math import isqrt
import json

from boundary import HERE, fit, four_model
import lift
import project


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mirrors')
    p.add_argument('orders')
    args = p.parse_args()
    src = json.loads((HERE/'boundary.json').read_text())
    rows, _, cones, signs, _, boundary, exp, _ = lift.problem(args.mirrors,args.orders,src)
    pin = {k:v for k,v in boundary.items() if k[0] == 3}
    # An all-integer dyadic upper approximation to 3^(-e/2).
    denominator = 2**80
    radius = {k:Q(isqrt(denominator**2//3**e)+1, denominator) for k,e in exp.items()}
    rejected = []
    for i,row in enumerate(rows):
        val = row.get((),0) + sum(a*pin[k] for k,a in row.items() if k in pin)
        low, high = val, val
        for k,a in row.items():
            if k and k not in pin:
                width = abs(a)*radius[k]
                low -= width if k not in signs or a<0 else 0
                high += width if k not in signs or a>0 else 0
        if low>0 or high<0:
            rejected.append([i,str(low),str(high)])
    side = project.linear_model(rows,cones,signs,exp,set(boundary))
    model, keys, _ = four_model(args.orders)
    assert set(keys)==set(boundary)
    point = {():Q(1), **boundary}

    def failures(values):
        totals = [[sum(c*values[k] for k,c in row.items()) for row in group] for group in side]
        return [sum(x!=0 for x in totals[0]),sum(x<0 for x in totals[1])]

    out = dict(nonempty_six_copy_rows=len(rows),dyadic_row_rejections=rejected,
               projected_rows=list(map(len,side)), initial_failures=failures(point))
    if any(out['initial_failures']):
        info, values, cert = fit.solve(model,keys,exp,pin,side)
        out['attempt'] = info
        if values is not None:
            out['final_failures'] = failures(values)
            if not any(out['final_failures']):
                out['assignment'] = [[k,str(values[k])] for k in keys]
        if cert:
            out['pinned_dual'] = cert
    (HERE/'projected.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print({k:v for k,v in out.items() if k not in ('assignment','pinned_dual')})


if __name__=='__main__':
    main()
