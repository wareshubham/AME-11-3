"""Try extending an exactly PPT three-copy point to the four-copy boundary."""
import argparse
from fractions import Fraction as Q
import json
import sys

from bridge import HERE, EXP
sys.path.insert(0, str(EXP/'four-copy-shared-boundary'))
import fit


def four_model(orders):
    model = fit.common.compile_model(fit.common.kernels(fit.common.SIZES))
    keys = sorted({key for symbols, _ in model.values() for key,_ in symbols if key})
    order = fit.common.bd.split.ref.order
    graphs = {k:order.edges(k) for k in keys}
    exponents = order.order_bounds(orders,sorted(set(graphs.values())))
    return model, keys, {k:exponents[g] for k,g in graphs.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('orders')
    args = parser.parse_args()
    result = json.loads((HERE/'result.json').read_text())
    pin = {(k,tuple(w)):Q(y) for (k,w),x,y in result['moments']}
    model, keys, exp = four_model(args.orders)
    assert set(pin) == {k for k in keys if k[0]==3}
    info, values, cert = fit.solve(model,keys,exp,pin)
    out = dict(search=info)
    if values:
        out['assignment'] = [[key,str(values[key])] for key in keys]
    if cert:
        out['pinned_dual'] = cert
    (HERE/'boundary.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(info)


if __name__ == '__main__':
    main()
