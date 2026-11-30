"""Count four-copy background orbits without enumerating the backgrounds."""

import json
from collections import Counter
from itertools import permutations


def action_cycle_sizes(action):
    unseen = set(action)
    sizes = []
    while unseen:
        point = unseen.pop()
        following = action[point]
        size = 1
        while following != point:
            unseen.remove(following)
            size += 1
            following = action[following]
        sizes.append(size)
    return tuple(sorted(sizes))


def fixed_counts(cycle_sizes, sites):
    # A cycle of length L contributes j*L sites and L supported labels
    # when each of its labels has the same positive multiplicity j.
    counts = {(0, 0): 1}
    for length in cycle_sizes:
        extended = Counter(counts)
        for (used, support), count in counts.items():
            for total in range(used + length, sites + 1, length):
                extended[total, support + length] += count
        counts = extended
    return [counts.get((sites, support), 0) for support in range(sites + 1)]


def background_orbits(copies, sites):
    labels = tuple(permutations(range(copies)))
    cycle_types = Counter(
        action_cycle_sizes({
            perm: tuple(left[perm[right[i]]] for i in range(copies))
            for perm in labels
        })
        for left in labels
        for right in labels
    )
    fixed_sums = [0] * (sites + 1)
    for cycle_sizes, multiplicity in cycle_types.items():
        for support, fixed in enumerate(fixed_counts(cycle_sizes, sites)):
            fixed_sums[support] += multiplicity * fixed
    group_size = len(labels) ** 2
    assert sum(cycle_types.values()) == group_size
    assert all(total % group_size == 0 for total in fixed_sums)
    return [total // group_size for total in fixed_sums]


if __name__ == "__main__":
    exact = background_orbits(copies=4, sites=10)
    assert sum(exact[:3]) == 21
    assert sum(exact[:5]) == 2042
    print(json.dumps({
        "background_sites": 10,
        "copies": 4,
        "orbits_by_exact_support": exact,
        "total_background_orbits": sum(exact),
    }))
