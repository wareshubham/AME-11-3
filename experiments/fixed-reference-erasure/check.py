"""Check one fixed reference by independent symplectic and density calculations."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from cross_cut_frames import DAHBI_GRAPH, DAHBI_BAD_CUTS, bad_cuts
sys.path.insert(0, str(HERE.parent / "nested-partial-transpose"))
from converse_control import marginal


def kernel(rows, n):
    rows = [[v % 3 for v in row] for row in rows]
    pivots = []
    for col in range(n):
        k = len(pivots)
        pivot = next((r for r in range(k, len(rows)) if rows[r][col]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        rows[k] = [(v * rows[k][col]) % 3 for v in rows[k]]
        for r in range(len(rows)):
            if r != k:
                h = rows[r][col]
                rows[r] = [(v-h*w) % 3 for v,w in zip(rows[r],rows[k])]
        pivots.append(col)
    basis = []
    for col in sorted(set(range(n))-set(pivots)):
        v = [0]*n
        v[col] = 1
        for i,p in enumerate(pivots):
            v[p] = -rows[i][col] % 3
        basis.append(v)
    return basis


def covering(n, k):
    # Match every (k-1)-set E to a distinct containing k-set A.
    physical = set(range(n))
    assigned = {}
    def augment(e, visited):
        for j in sorted(physical-e):
            a = e | {j}
            if a in visited:
                continue
            visited.add(a)
            if a not in assigned or augment(assigned[a], visited):
                assigned[a] = e
                return True
        return False
    targets = {frozenset(t) for t in combinations(range(n), k-1)}
    for e in sorted(targets, key=lambda t: tuple(sorted(t))):
        assert augment(e, set())
    picked = {}
    for t in combinations(range(n), k):
        a = frozenset(t)
        e = assigned.get(a, a-{min(a)})
        picked[a], = a-e
    assert {a-{j} for a,j in picked.items()} == targets
    return picked


def graph_control():
    graph = [[int(x) for x in row] for row in DAHBI_GRAPH]
    assert set(bad_cuts(graph)) == set(DAHBI_BAD_CUTS)
    failures = {frozenset(i-2 for i in cut if i != 1) for cut in DAHBI_BAD_CUTS}
    assert all(1 in cut for cut in DAHBI_BAD_CUTS)
    phys = set(range(10))
    pairs = covering(10, 5)
    x = np.array(kernel([graph[0][1:]], 10), dtype=np.int64)
    z = x @ np.array([row[1:] for row in graph[1:]],dtype=np.int64) % 3
    assert len(x) == 9
    spectrum = Counter()
    selected = Counter()
    detected = set()
    passed_physical = 0
    first_squares = Counter()
    for a, chosen in pairs.items():
        b = sorted(phys-a)
        xb = x.copy()
        xb[:,b] *= -1
        form = (xb@z.T-z@xb.T) % 3
        for j in sorted(a):
            equations = form.tolist()+[xb[:,j].tolist(),z[:,j].tolist()]
            surviving_radical = kernel(equations,len(x))
            residual = 3**len(surviving_radical)-1
            # K = Tr_j Y uses all surviving words, then squares on nine sites.
            sub = np.array(kernel(equations[-2:],len(x)),dtype=np.int64)
            coeff = np.array(kernel((sub@form@sub.T).tolist(),len(sub)),dtype=np.int64)
            assert len(sub)==7 and len(coeff)==1
            root = (coeff@sub)[0] % 3
            if residual:
                v, = surviving_radical
                assert list(root)==v or list(2*root%3)==v
            first_squares[(len(sub), len(coeff))]+=1
            e = a-{j}
            assert residual == (2 if e in failures else 0)
            spectrum[residual] += 1
            if j == chosen:
                selected[residual] += 1
                if residual:
                    detected.add(e)
        # Cut entropy via crossing rank, independent of the radical check.
        sites = [v+1 for v in b]
        outside = sorted(set(range(11))-set(sites))
        assert not kernel([[graph[t][v] for v in sites] for t in outside],5)
        passed_physical += 1
    assert detected == failures
    assert first_squares=={(7,1):1260}
    return dict(direct_cuts=462, physical_flat=passed_physical, reference_failed=len(detected),
                all_erasures=dict(sorted(spectrum.items())), chosen_erasures=dict(sorted(selected.items())),
                first_power_radical_dimension_one=sum(first_squares.values()),
                failed_reference_cuts=sorted([sorted([1]+[i+2 for i in e]) for e in detected]))


def norm2(parts):
    return sum(int(v)**2 for part in parts for v in part.flat)


def input_basis():
    basis = []
    for v in [(1,-1,0),(1,1,-2)]:
        basis.append((np.diag(v),np.zeros((3,3),dtype=np.int64)))
    for a,b in combinations(range(3),2):
        x = np.zeros((3,3),dtype=np.int64)
        x[a,b] = x[b,a] = 1
        y = x.copy()
        y[b,a] = -1
        basis.extend([(x,np.zeros_like(x)),(np.zeros_like(y),y)])
    return basis


def channel_gram(tensor, axes, norm):
    d = int(np.prod([tensor[0].shape[i] for i in axes]))
    re,im = [m.reshape(d,3,d,3) for m in marginal(tensor,(*axes,3))]
    blocks = []
    inputs = input_basis()
    for h,k in inputs:
        def contract(m,H):
            return np.einsum('icjd,dc->ij',m,H)
        blocks.append((contract(re,h)-contract(im,k),contract(im,h)+contract(re,k)))
    norms = [Q(norm2(H),3) for H in inputs]
    # Operator matrix in the orthogonal, unnormalized input basis.
    return [[Q(d*sum(int(np.sum(a*b)) for a,b in zip(u,v)),norm**2)/norms[i]
             for v in blocks] for i,u in enumerate(blocks)]


def trace_product(a,b):
    return sum(row[j]*b[j][i] for i,row in enumerate(a) for j in range(len(row)))


def tensor_trial(shifts):
    # An exactly normalized Choi vector up to its common norm. Distinct
    # shifts give orthogonal monomial unitaries with fourth-root phases.
    re = np.zeros((3,3,9,3),dtype=np.int64)
    im = np.zeros_like(re)
    for u,(l,r) in enumerate(shifts):
        for e in range(3):
            for j in range(3):
                phase = ((e+1)*(j+u)+e*u**2) % 4
                b = 3*((e+l)%3)+(j+r)%3
                re[e,j,b,u] = (1,0,-1,0)[phase]
                im[e,j,b,u] = (0,1,0,-1)[phase]
    # Logical basis rotation with nonreal entries, scaled by five.
    h,k = np.diag([3,3,5]),np.array([[0,4,0],[4,0,0],[0,0,0]])
    tensor = (re@h-im@k,re@k+im@h)
    norm = norm2(tensor)
    for axes,dim in [((0,1),9),((2,),9),((3,),3)]:
        m,n = marginal(tensor,axes)
        assert np.array_equal(dim*m,norm*np.eye(dim,dtype=np.int64)) and not np.any(n)
    ra,ia = [m.reshape(9,9,9,9).transpose(0,3,2,1).reshape(81,81)
             for m in marginal(tensor,(0,1,2))]
    square = ra@ra-ia@ia,ra@ia+ia@ra
    erased = [81*np.trace(m.reshape(3,3,9,3,3,9),axis1=1,axis2=4).reshape(27,27)
              for m in square]
    erased[0] -= norm**2*np.eye(27,dtype=np.int64)
    loss = Q(norm2(erased),27*norm**4)
    defect = 9*Q(norm2(marginal(tensor,(0,3))),norm**2)-1
    e,a,b = [channel_gram(tensor,axes,norm) for axes in [(0,),(0,1),(2,)]]
    assert a == b
    assert loss == trace_product(e,b)
    assert defect == sum(row[i] for i,row in enumerate(e))
    intermediate = trace_product(e,e)
    assert defect**2/8 <= intermediate <= loss <= defect
    return dict(shifts=shifts,reference_defect=str(defect),gram_square=str(intermediate),
                erasure_loss=str(loss))


def eisenstein_product(z, w):
    a,b = z
    c,d = w
    return a@c-b@d, a@d+b@c-b@d


def small_graph_control(graph):
    flat = bad_cuts(graph)
    x = np.array(kernel([graph[0][1:]],4),dtype=np.int64)
    z = x@np.array([row[1:] for row in graph[1:]]) % 3
    phases = [sum(graph[i][j]*v[i]*v[j] for i,j in combinations(range(5),2))%3
              for v in product(range(3),repeat=5)]
    # Integer coefficients in the basis 1, omega, where omega^2=-1-omega.
    ket = [np.array([p[t] for t in phases],dtype=np.int64).reshape((3,)*5)
           for p in ((1,0,-1),(0,1,-1))]
    losses = Counter()
    for a in covering(4,2):
        b = sorted(set(range(4))-a)
        v = x.copy()
        v[:,b] *= -1
        form = (v@z.T-z@v.T).tolist()
        for j in sorted(a):
            e, = a-{j}
            rad = kernel(form+[v[:,j].tolist(),z[:,j].tolist()],len(x))
            axes = [e+1,j+1,b[0]+1,b[1]+1,0]
            r,t = [part.transpose(axes).reshape(81,3) for part in ket]
            raw = eisenstein_product((r,t),((r-t).T,-t.T))
            y = [m.reshape(9,9,9,9).transpose(0,3,2,1).reshape(81,81) for m in raw]
            def erase(parts):
                return [np.trace(m.reshape(3,3,9,3,3,9),axis1=1,axis2=4).reshape(27,27)
                        for m in parts]
            f = erase(eisenstein_product(y,y))
            denominator = 27**2  # y is 27 times the normalized scaled partial transpose.
            if rad:
                kk = eisenstein_product(erase(y),erase(y))
                assert len(rad)==1 and all(np.array_equal(m,3*n) for m,n in zip(f,kk))
            r,t = f
            r = r-denominator*np.eye(27,dtype=np.int64)
            loss = Q(int(np.sum(r*r-r*t+t*t)),27*denominator**2)
            assert loss==3**len(rad)-1
            losses[int(loss)]+=1
    return dict(direct_bad_cuts=flat, exact_dense_losses=dict(sorted(losses.items())))


def segment():
    m, n = 243, 3**10
    def top(t):
        return 3*t*t + 2*t*(1-t)/m + 3*((1-t)/m)**2
    def purity(t):
        return 3*t*t + Q(9,n)*(1-t*t)
    lo, hi = Q(72,125), Q(577,1000)
    for t in [Q(),lo,hi,Q(1)]:
        assert (top(t)-1)*m*m == 6*(29444*t*t+80*t-9841)
        assert purity(t) == (1+(n//3-1)*t)**2*3*Q(9,n*n)+(n-3)*(1-t)**2*Q(9,n*n)
    assert top(lo)<1<top(hi)
    return dict(boundary_polynomial=[29444,80,-9841], bracket=[str(lo),str(hi)],
                feasible_t=str(lo), feasible_max_erased_eigenvalue=str(top(lo)),
                feasible_purity=str(purity(lo)), upper_purity_on_segment=str(purity(hi)))


def main():
    controls = [tensor_trial(s) for s in [
        [(0,0),(1,0),(2,0)], [(0,0),(0,1),(0,2)], [(0,0),(1,0),(0,1)]]]
    assert any(Q(t['reference_defect'])==0 for t in controls)
    assert any(0<Q(t['gram_square'])<Q(t['erasure_loss'])<Q(t['reference_defect']) for t in controls)
    cycle = [[int((i-j)%5 in (1,4)) for j in range(5)] for i in range(5)]
    leaf = [[0,1,0,0,0],[1,0,0,1,1],[0,0,0,1,2],[0,1,1,0,0],[0,1,2,0,0]]
    controls5 = [small_graph_control(g) for g in (cycle,leaf)]
    assert not controls5[0]['direct_bad_cuts'] and controls5[0]['exact_dense_losses']=={0:12}
    assert controls5[1]['direct_bad_cuts']==[(1,2)] and controls5[1]['exact_dense_losses']=={0:9,2:3}
    print(json.dumps(dict(graph=graph_control(), five_qutrit_graph_controls=controls5,
                          complex_controls=controls, graph_segment=segment()),indent=2))


if __name__ == '__main__':
    main()
