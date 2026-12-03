"""Replay the pair-packing constants and local overlap inequality exactly."""
from fractions import Fraction
from itertools import combinations, product
from math import prod


def compare(overlaps):
    sites = range(len(overlaps))
    # Each radius-one summand is a tensor of P or I-P at a single site.
    local_traces = [((a, 1-a), (1-a, 1+a)) for a in overlaps]
    radius_trace = sum(
        prod(local_traces[i][int(i == u)][int(i == v)] for i in sites)
        for u, v in product((None, *sites), repeat=2)
    )
    triple_bound = 2*sum(
        prod(overlaps[i] for i in subset)
        for subset in combinations(sites, 3) if subset != (0, 1, 2)
    )
    return radius_trace, triple_bound


def main():
    # Bilinearity in the two extension overlaps means the four corners
    # suffice for the inequality over the full unit square.
    checked = 0
    for inputs in product((0, 1), repeat=3):
        differences = inputs.count(0)
        if differences == 0:
            continue
        for x, y in product((0, 1), repeat=2):
            trace, upper = compare((*inputs, x, y))
            expected = (0, 2*x + 2*y - x*y, 2*x*y, 0)[differences]
            if trace != expected or trace > upper:
                raise ValueError("Radius-one trace bound failed")
            checked += 1
    m = 3**3
    lower_coefficient = Fraction((11*m)**2, 3**5) - 11*m
    upper_coefficient = 4*m**2*sum(
        Fraction(1, 3**len(set(subset) & {0, 1, 2}))
        for subset in combinations(range(5), 3) if subset != (0, 1, 2)
    )
    bound = lower_coefficient / upper_coefficient
    if bound != Fraction(11, 810):
        raise ValueError("The rational constant differs from the proof")

    # The four-qutrit index-one array saturates the exact radius-one count.
    control = [(a, b, (a+b) % 3, (a+2*b) % 3) for a, b in product(range(3), repeat=2)]
    if not all(sum(x != y for x, y in zip(u, v, strict=True)) >= 3
               for u, v in combinations(control, 2)):
        raise ValueError("The four-qutrit packing control is not separated")
    if len(control)*(1 + 4*2) != 3**4:
        raise ValueError("The four-qutrit packing control is not tight")
    print(f"{checked} overlap corners checked; exact loss bound {bound}; four-qutrit packing control passed.")


if __name__ == "__main__":
    main()
