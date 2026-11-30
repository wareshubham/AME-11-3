"""Give exact one-site paired-swap bounds from complementary spectral intervals."""

from fractions import Fraction as Q

from four_copy_paired_swaps import multinomial, per_swap_word
from four_copy_postselection import Row, sign_shapes


def extreme_spectrum(probabilities, a):
    b = 10 - a
    ca, cb = probabilities[a] / 6, probabilities[b] / 6
    cap_a = Q(2**(4-min(a, 4)), 3**6)
    cap_b = Q(2**(4-min(b, 4)), 3**6)
    lower = max(-ca, cb-cap_b)
    upper = min(cap_a-ca, cb)
    if not lower <= 0 <= upper:
        raise ValueError("Invalid trace-zero spectral interval")
    sums = [min(j*upper, -(6-j)*lower) for j in range(7)]
    return [sums[j+1]-sums[j] for j in range(6)]


def reference_bounds():
    probabilities = per_swap_word(11)
    spectra = {a: extreme_spectrum(probabilities, a) for a in range(0, 11, 2)}
    for a, spectrum in spectra.items():
        if spectrum != [-value for value in reversed(spectra[10-a])]:
            raise ValueError("Spectral envelope violates complementary symmetry")
    for shape in sign_shapes(11, probabilities):
        both_plus, left, right, both_minus = shape
        if not both_plus:
            continue
        a, b = left + both_minus, right + both_minus
        u, v = spectra[a], spectra[b]
        lower = sum(x*y for x, y in zip(u, reversed(v), strict=True))
        upper = sum(x*y for x, y in zip(u, v, strict=True))
        if left == right == 0:
            lower = max(lower, Q(0))
        if both_plus == 1 and both_minus == 0:
            upper = min(upper, Q(0))
        weight = probabilities[a] * probabilities[b]
        midpoint = Q(5, 12) * weight
        low, high = midpoint + lower/6, midpoint + upper/6
        if not Q(7, 18)*weight <= low <= high <= Q(5, 9)*weight:
            raise ValueError("Spectral envelope conflicts with the original entrywise bounds")
        # orbit_terms counts both exchanged representatives.
        coefficient = Q(1, 2 * multinomial(shape) * both_plus)
        key = (1, shape)
        yield Row("reference_spectral_lower", (shape,), {key: -coefficient}, -low)
        yield Row("reference_spectral_upper", (shape,), {key: coefficient}, high)


def audit_reference(features, rows):
    counts = {"lower": 0, "upper": 0}
    for row in rows:
        lhs = sum(factor * features.get(key, 0) for key, factor in row.coefficients.items())
        if lhs > row.rhs:
            counts[row.family.rsplit("_", 1)[-1]] += 1
    return counts


def strengthen_reference_bounds(bounds):
    replacements = {("flat_" + row.family.rsplit("_", 1)[-1], row.label): row
                    for row in reference_bounds()}
    strengthened = []
    for row in bounds:
        replacement = replacements.pop((row.family, row.label), None)
        if replacement is not None:
            if replacement.coefficients != row.coefficients or replacement.rhs > row.rhs:
                raise ValueError("Spectral inequality does not refine the original bound")
            row = row._replace(rhs=replacement.rhs)
        strengthened.append(row)
    if replacements:
        raise ValueError("Missing original reference bounds")
    return strengthened
