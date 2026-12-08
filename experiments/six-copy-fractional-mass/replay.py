"""Replay the finite-spectrum bounds with standard-library rational arithmetic."""
from fractions import Fraction as Q
from itertools import combinations, permutations
import json
from math import floor, prod
from pathlib import Path
import sys


def determinant(matrix):
    k = len(matrix)
    return sum(
        (-1)**sum(i > j for i, j in combinations(p, 2))
        * prod(matrix[row][col] for row, col in enumerate(p))
        for p in permutations(range(k))
    )


def principal_minors(moment):
    for size, at in (
        (4, lambda j: moment[j]),
        (3, lambda j: moment[j] - moment[j+2]),
        (3, lambda j: moment[j] + moment[j+1]),
        (3, lambda j: moment[j] - moment[j+1]),
    ):
        for length in range(1, size + 1):
            for index in combinations(range(size), length):
                yield determinant([[at(i+j) for j in index] for i in index])


def above_gap(value, alpha):
    """Compare a rational value to alpha - alpha**(3/2) without rounding."""
    if value < 0:
        return False
    return value >= alpha or (alpha-value)**2 <= alpha**3


def endpoint(a, b, moments, direction):
    mean = direction * Q(1, 3**a)
    second = Q(3)**(2*b-11)
    dimension = 3**(a+b)
    u = (mean + second) / (1 + mean)
    p = (second - mean**2) / (1 + 2*mean + second)
    alpha = dimension*p - floor(dimension*p)
    scale = (1+u)**3 / dimension
    previous = Q(4,15) * min(alpha, 1-alpha)
    if alpha:
        assert not above_gap(previous, alpha)
    else:
        assert above_gap(previous, alpha)
    checks = []
    for degree, factor in ((3, Q(1)), (5, 2*u*u - u + Q(3,4))):
        base = (1-p)*u**degree-p
        signed = direction*moments[degree]
        relative = (signed-base)/(factor*scale)
        checks.append(dict(degree=degree, signed_moment=str(signed), base=str(base),
                           scale=str(factor*scale), passes=above_gap(relative, alpha)))
    return dict(direction=direction, alpha=str(alpha), old_cubic_gain=str(scale*previous),
                checks=checks)


def main():
    spectra, old, out = map(Path, sys.argv[1:])
    original = json.loads(old.read_text())
    expected = original["finite_cubic_gains_lower_upper"]
    measures = json.loads(spectra.read_text())["measures"]
    assert len(measures) == len(expected) == 9
    rows = []
    sharper = failures = minors = atoms = 0
    for (a, b, c), raw_atoms in measures:
        law = [(Q(x), Q(q)) for x, q in raw_atoms]
        assert all(-1 <= x <= 1 and q > 0 for x, q in law)
        atoms += len(law)
        moments = [sum(q*x**r for x, q in law) for r in range(7)]
        assert moments[:3] == [1, Q(1,3**a), Q(3)**(2*b-11)]
        ps = list(principal_minors(moments))
        assert len(ps) == 36 and min(ps) >= 0
        minors += len(ps)
        bounds = [endpoint(a, b, moments, direction) for direction in (1, -1)]
        assert [bound["old_cubic_gain"] for bound in bounds] == expected[str((a,b,c))]
        sharper += sum(bound["alpha"] != "0" for bound in bounds)
        failures += sum(not check["passes"] for bound in bounds for check in bound["checks"])
        rows.append(dict(cut=(a,b,c), atom_count=len(law), endpoints=bounds))
    assert minors == original["standalone_spectral_minors"]
    report = dict(cuts=rows, atoms=atoms, spectral_minors=minors,
                  strictly_improved_endpoints=sharper, old_endpoint_reproduction=2*len(rows),
                  new_endpoint_checks=4*len(rows), new_endpoint_failures=failures)
    out.write_text(json.dumps(report, indent=2) + "\n")
    print({key: value for key, value in report.items() if key != "cuts"})


if __name__ == "__main__":
    main()
