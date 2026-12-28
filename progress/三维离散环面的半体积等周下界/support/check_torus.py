"""Boundary as the number of indexed, positively oriented crossings."""

import json
from collections import Counter
from itertools import combinations, product


def grid(m):
    pts = list(product(range(m), repeat=3))
    edges = [(x, x[:i] + ((x[i] + 1) % m,) + x[i + 1 :]) for x in pts for i in range(3)]

    def boundary(s):
        return sum((x in s) != (y in s) for x, y in edges)

    row = {"m": m, "bound": 2 * m * m}
    for axis in range(3):
        for offset in range(m):
            slab = {x for x in pts if (x[axis] + offset) % m < m // 2}
            assert 2 * len(slab) == m**3 and boundary(slab) == 2 * m * m
    row["equal_slabs"] = 3 * m
    if m == 2:
        hist = Counter(boundary(set(s)) for s in combinations(pts, len(pts) // 2))
        assert min(hist) == 2 * m * m
        row["all_halfsets_by_boundary"] = dict(sorted(hist.items()))
    return row


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable assertions")
    print(json.dumps([grid(m) for m in range(2, 19, 2)], indent=2))
