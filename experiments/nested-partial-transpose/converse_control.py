"""Exact checks of the traced-square factorization on integer complex amplitudes."""
from itertools import combinations, permutations, product
import json

import numpy as np


def adjoint_gram(rows):
    re, im = rows
    return re @ re.T + im @ im.T, im @ re.T - re @ im.T


def marginal(tensor, axes):
    rest = tuple(i for i in range(tensor[0].ndim) if i not in axes)
    size = int(np.prod([tensor[0].shape[i] for i in axes]))
    return adjoint_gram([part.transpose(axes+rest).reshape(size, -1) for part in tensor])


def check_factorization(tensor):
    e, j, b, c = tensor[0].shape
    n = e*j*b
    reduced = marginal(tensor, (0, 1, 2))
    re, im = (m.reshape(e,j,b,e,j,b).transpose(0,1,5,3,4,2).reshape(n,n) for m in reduced)
    square = re@re-im@im, re@im+im@re
    lhs = [np.trace(m.reshape(e,j,b,e,j,b), axis1=1, axis2=4) for m in square]

    ec = [m.reshape(e,c,e,c) for m in marginal(tensor, (0,3))]
    bc = [m.reshape(b,c,b,c) for m in marginal(tensor, (2,3))]
    def link(left, right):
        return np.einsum('ecft,dtbc->ebfd', left, right)
    rhs = link(ec[0],bc[0])-link(ec[1],bc[1]), link(ec[0],bc[1])+link(ec[1],bc[0])
    for direct, linked in zip(lhs, rhs, strict=True):
        assert np.array_equal(direct, linked)

    norm = sum(int(np.sum(m*m)) for m in tensor)
    flat = np.array_equal(lhs[0].reshape(e*b,e*b)*b**2, norm**2*np.eye(e*b, dtype=np.int64))
    return flat and not np.any(lhs[1])


def arrange(real, imag, remaining, erased, block, omitted):
    order = (*remaining, erased, *block, omitted)
    q = real.shape[0]
    shape = q**len(remaining), q, q**len(block), q
    return [part.transpose(order).reshape(shape) for part in (real, imag)]


def main():
    # At most 81 amplitudes with both coefficients bounded by 3, so even a
    # fully expanded sum for one quartic entry is safely inside signed int64.
    rng_indices = np.indices((3,)*4)
    a,j,b,c = rng_indices
    real = ((2*a + j*b + b*c + c) % 7)-3
    imag = ((a*b + j*c + 2*c + b) % 5)-2
    imaginary_entries = 0
    for e, site, other, omitted in permutations(range(4)):
        t = arrange(real, imag, (e,), site, (other,), omitted)
        imaginary_entries += np.count_nonzero(marginal(t,(0,3))[1])
        check_factorization(t)
    assert imaginary_entries > 0

    cycle = np.array([(-1)**sum(x[i]*x[(i+1)%5] for i in range(5))
                      for x in product(range(2), repeat=5)], dtype=np.int64).reshape((2,)*5)
    zero = np.zeros_like(cycle)
    for pair in combinations(range(5),2):
        m, _ = marginal((cycle,zero),pair)
        assert np.array_equal(m,8*np.eye(4,dtype=np.int64))
    count = 0
    for omitted in range(5):
        retained = set(range(5))-{omitted}
        for erased in sorted(retained):
            for e in sorted(retained-{erased}):
                block = sorted(retained-{erased,e})
                assert check_factorization(arrange(cycle,zero,(e,),erased,block,omitted))
                count += 1
    assert count == 60

    # Two Bell pairs on E:B0 and B1:C, with the erased site pure.
    product_state = np.zeros((3,)*5, dtype=np.int64)
    product_state[0,0,0,0,0] = 1
    imag = np.zeros_like(product_state)
    assert not check_factorization(arrange(product_state,imag,(0,),1,(2,3),4))
    pairs = np.zeros_like(product_state)
    for u,v in product(range(3), repeat=2):
        pairs[u,0,u,v,v] = 1
    assert check_factorization(arrange(pairs,imag,(0,),1,(2,3),4))
    assert not np.array_equal(marginal((pairs,imag),(0,1))[0],np.eye(9,dtype=np.int64))
    assert np.array_equal(marginal((pairs,imag),(2,3))[0],np.eye(9,dtype=np.int64))
    print(json.dumps(dict(complex_qutrit_factorizations=24, cycle_flat_erasures=count,
                          product_rejected=True, one_erasure_with_nonflat_own_side=True),indent=2))


if __name__ == '__main__':
    main()
