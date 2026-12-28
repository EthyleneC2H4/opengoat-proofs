"""Verify the depth bound for every Boolean function on at most four bits.
The integer coefficient test covers the full real probability interval.
"""

import json
from collections import Counter
from itertools import product


def check(n):
    points = list(product((0, 1), repeat=n))
    states = sorted(product((-1, 0, 1), repeat=n), key=lambda r: r.count(-1))
    pos = {r: i for i, r in enumerate(states)}
    branches = [
        [
            (pos[r[:i] + (0,) + r[i + 1 :]], pos[r[:i] + (1,) + r[i + 1 :]])
            for i in range(n)
            if r[i] < 0
        ]
        for r in states
    ]
    masks = [
        sum(
            1 << j
            for j, x in enumerate(points)
            if all(b < 0 or a == b for a, b in zip(x, r))
        )
        for r in states
    ]
    full = (1 << len(points)) - 1
    tables = 1 << len(points)
    histogram = Counter()
    signatures = set()
    for table in range(tables):
        # Evaluate every subcube bottom-up. Its unrestricted coordinates
        # are the choices for the next decision-tree node.
        depth = []
        terms = [0] * (n + 1)
        counts = [[0] * (n + 1) for _ in range(n)]
        for mask, children in zip(masks, branches):
            part = mask & table
            k = len(children)
            if part == mask:
                terms[n - k] |= mask
            if part in (0, mask):
                h = 0
            else:
                h = 1 + min(max(depth[i], depth[j]) for i, j in children)
            depth.append(h)
            for t in range(h):
                counts[t][k] += 1
        # Least DNF width: all true points lie in true subcubes
        # fixing at most that many coordinates.
        covered = 0
        for w in range(n + 1):
            covered |= terms[w]
            if covered == table:
                break
        assert covered == table and not (covered & (full ^ table))
        histogram[w] += 1
        for t, row in enumerate(counts):
            assert not any(row[: t + 1])
            signatures.add((w, t, tuple(row)))
    for w, t, coeff in signatures:
        if w == 0:
            assert not any(coeff)
            continue
        if t == 0:
            continue  # the total probability mass is 1
        # p >= 1/(5w) is trivial. For 0 <= p <= 1/(5w), each
        # surviving term has p^k <= p^t/(5w)^(k-t), k > t.
        # Drop (1-p)^(n-k) and clear the remaining denominators.
        lhs = sum(c * (2**k) * (5 * w) ** (n - k) for k, c in enumerate(coeff))
        assert lhs <= 2**n * (5 * w) ** n
    return {
        "n": n,
        "functions": tables,
        "restrictions_per_function": len(states),
        "by_minimal_dnf_width": dict(sorted(histogram.items())),
        "distinct_width_threshold_profiles": len(signatures),
        "subcube_cases": tables * len(states),
    }


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable Python assertions")
    print(json.dumps([check(n) for n in range(5)], indent=2))
