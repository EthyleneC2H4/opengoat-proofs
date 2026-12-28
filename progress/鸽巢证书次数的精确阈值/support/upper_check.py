"""Exact polynomial check: sum the row telescope and collision multiples over the integers."""

import json
from collections import Counter
from itertools import combinations, product


def check(n):
    # Keys are tuples of variable numbers, sorted by pigeon.
    # Empty tuple is 1. Keep the signed coefficient of each monomial.
    total = Counter()
    row_terms = 0
    collisions = 0
    for i in range(n + 1):
        for choices in product(range(n), repeat=i):
            monomial = tuple(k * n + j for k, j in enumerate(choices))
            row_terms += 1
            total[monomial] += 1
            for j in range(n):
                total[monomial + (i * n + j,)] -= 1
    for f in product(range(n), repeat=n + 1):
        i, k = next((i, k) for i, k in combinations(range(n + 1), 2) if f[i] == f[k])
        j = f[i]
        residual = tuple(t * n + v for t, v in enumerate(f) if t not in (i, k))
        assert len(residual) == n - 1
        total[tuple(sorted(residual + (i * n + j, k * n + j)))] += 1
        collisions += 1
    reduced = {term: c for term, c in total.items() if c}
    assert reduced == {(): 1}
    return {
        "holes": n,
        "max_row_degree": n,
        "row_terms": row_terms,
        "collision_terms": collisions,
        "constant_term": reduced[()],
        "other_nonzero_terms": len(reduced) - 1,
    }


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable Python assertions")
    print(json.dumps([check(n) for n in range(6)], indent=2))
