"""Use the exact exchange symmetry of the two copy pairs."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache

from four_copy_paired_swaps import Model, collapse
from three_copy_fine_budget import subcounts


COUNT_EXCHANGE = (0, 1, 3, 2, 4, 5, 6, 8, 7)
SIGN_EXCHANGE = (0, 2, 1, 3)


def exchanged(count, permutation=COUNT_EXCHANGE):
    return tuple(count[i] for i in permutation)


@cache
def representative(count, permutation=COUNT_EXCHANGE):
    return min(count, exchanged(count, permutation))


class PairExchangeModel(Model):
    def equalities(self, count):
        yield self.shapes[representative(collapse(count, 1), SIGN_EXCHANGE)], 1
        combined = Counter()
        for sample, value in subcounts(count, self.order):
            combined[self.moments[representative(sample)]] += value
        yield from combined.items()


def orbit_rows(base, source, permutation, targets):
    rows = {}
    for count, index in source.items():
        other = exchanged(count, permutation)
        if base.targets[index] != base.targets[source[other]]:
            raise ValueError("Exchange changed a target")
        if count <= other:
            rows[count] = len(targets)
            targets.append(base.targets[index] * (1 if count == other else 2))
    return rows


def quotient(base):
    targets, cells, caps, groups = [], [], [], defaultdict(list)
    shapes = orbit_rows(base, base.shapes, SIGN_EXCHANGE, targets)
    moments = orbit_rows(base, base.moments, COUNT_EXCHANGE, targets)
    cap_lookup = dict(zip(base.cells, base.caps, strict=True))
    for count, cap in cap_lookup.items():
        other = exchanged(count)
        if cap_lookup.get(other) != cap:
            raise ValueError("Exchange changed an allowed cell or its projection cap")
        if count <= other:
            groups[collapse(count, 0)].append(len(cells))
            cells.append(count)
            caps.append(cap * (1 if count == other else 2))
    return PairExchangeModel(base.order, cells, shapes, moments, targets, caps, groups)


def collect_masses(law):
    result = defaultdict(int)
    for count, value in law.items():
        result[representative(count)] += value
    return result


def split_masses(law):
    result = {}
    for count, value in law.items():
        other = exchanged(count)
        if count == other:
            result[count] = value
        else:
            result[count] = result[other] = value * Fraction(1, 2)
    return result
