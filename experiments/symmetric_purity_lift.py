"""Two-copy moments of explicit globally symmetric multi-copy trial states."""
from fractions import Fraction
from itertools import combinations, product
from math import comb

import numpy as np
from scipy.optimize import linprog
from sympy import Matrix


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for m in range(minimum,n+1):
        for rest in partitions(n-m,m):
            yield (m,)+rest


def moments(blocks, ghz=False):
    # A negative block uses its alternating rather than symmetric power.
    coeff = [Fraction(1)]
    for block in blocks:
        m = abs(block)
        sign = 1 if block>0 else -1
        local = [comb(m,j)*Fraction(3**(m-j)+sign*3**j,3**m+sign) for j in range(m+1)]
        if ghz:
            local = [Fraction(comb(m,j),3**(min(j,m-j) if block<0 else int(0<j<m)))
                     for j in range(m+1)]
        nxt = [Fraction()]*(len(coeff)+m)
        for i,x in enumerate(coeff):
            for j,y in enumerate(local):
                nxt[i+j] += x*y
        coeff = nxt
    return [v/comb(11,j) for j,v in enumerate(coeff[:6])]


def golay_statistics():
    g = np.array([2,0,1,2,1,1])
    gen = np.array([np.pad(g,(i,5-i)) for i in range(6)])
    for j in range(6):
        gen[j] = gen[j]*int(gen[j,j])%3
        for i in range(6):
            if i != j:
                gen[i] = (gen[i]-gen[i,j]*gen[j])%3
    dual = np.column_stack((-gen[:,6:].T,np.eye(5,dtype=int)))
    assert not np.any(gen@dual.T%3)
    for matrix in (gen,dual):
        words = np.array(list(product(range(3),repeat=len(matrix))))@matrix%3
        size = len(words)
        masks = (words!=0)@(2**np.arange(11))
        kernel = np.bincount(masks,minlength=2048)
        for i in range(11):
            for mask in range(2048):
                if mask&(1<<i):
                    kernel[mask] += kernel[mask^(1<<i)]
        css, occupation = [], []
        for j in range(6):
            cuts = [m for m in range(2048) if m.bit_count()==j]
            css.append(Fraction(sum(int(kernel[m]*kernel[2047^m]) for m in cuts),size*len(cuts)))
            occupation.append(Fraction(sum(int(kernel[m]+kernel[2047^m]-2) for m in cuts),
                                       (size-1)*len(cuts)))
        yield size, Matrix(css), Matrix(occupation)


def main():
    trials = set(partitions(11))
    for blocks in partitions(11):
        for count in range(2,len(blocks)+1,2):
            for selected in combinations(range(len(blocks)),count):
                trials.add(tuple(sorted(-m if k in selected else m for k,m in enumerate(blocks))))
    trials = sorted(trials)
    target = Matrix([Fraction(1,3**s) for s in range(6)])
    mat = Matrix([moments(row) for row in trials]).T
    scales = np.array([3**s for s in range(6)])
    codes = list(golay_statistics())
    products = sorted({tuple(sorted(-m if m==4 and idx in chosen else m
                                   for idx,m in enumerate(part)))
                       for part in partitions(11)
                       for count in range(part.count(4)+1)
                       for chosen in [tuple(i for i,m in enumerate(part) if m==4)[:count]]})
    product_matrix = Matrix([moments(row,ghz=True) for row in products]).T
    for t in [2,3,4,9,27,81]+[243*k for k in range(1,21)]:
        columns = []
        heights = []
        for m in range(1,6):
            a = 3**m
            if t%a:
                continue
            heights.append(m)
            c = Fraction(t//a-a,t-1)
            even = Matrix(moments((m,11-m)))
            odd = Matrix(moments((-m,m-11)))
            columns.append(((1+c)*even+(1-c)*odd)/2)
        # The sign-power trials remain available only up to their dimension.
        allowed = [i for i,row in enumerate(trials) if all(x>0 or 3**abs(x)>=t for x in row)]
        matrix = Matrix.hstack(mat[:,allowed],*columns)
        labels = [trials[i] for i in allowed]+[f"rectangle {m}" for m in heights]
        for size,css,occupation in codes:
            r = (t+size-1)//size
            # Use the t-copy marginal if r*size exceeds t.
            repeated = ((r-1)*Matrix.ones(6,1)+r*(size-1)*occupation)/(r*size-1)
            matrix = matrix.row_join(css).row_join(repeated)
            labels.extend([f"CSS {size}", f"occupation {size} x {r}"])
        matrix = matrix.row_join(product_matrix)
        labels.extend([f"GHZ/AME4 {row}" for row in products])
        result = linprog(np.zeros(len(labels)),A_eq=np.array(matrix,float)*scales[:,None],
                         b_eq=np.ones(6),bounds=(0,None),method='highs')
        if result.success:
            support = np.flatnonzero(result.x>1e-9).tolist()
            used = matrix[:,support]
            weights = used.gauss_jordan_solve(target)[0]
            assert min(weights)>0 and used*weights==target
            print(t,[(labels[i],str(w)) for i,w in zip(support,weights)])
        else:
            print(t,result.message)
    print("Five-site moment for two alternating blocks:",moments((-6,-5))[5])


if __name__=='__main__':
    main()
