"""Independent decision tree search on truth tables with at most four variables."""
from collections import Counter
from functools import cache
import json


@cache
def leaves(n, mask):
    if mask == 0 or mask == (1 << (1 << n)) - 1:
        return 1
    best = 1 << n
    for i in range(n):
        left = right = 0
        lo = (1 << i) - 1
        for x in range(1 << (n - 1)):
            index = (x & lo) | ((x & ~lo) << 1)
            left |= ((mask >> index) & 1) << x
            right |= ((mask >> (index + (1 << i))) & 1) << x
        best = min(best, leaves(n - 1, left) + leaves(n - 1, right))
    return best


def test(n):
    size = 1 << n
    hist = [Counter() for _ in range(n + 1)]
    for mask in range(1 << size):
        cost = leaves(n, mask)
        neighbors = [leaves(n, mask ^ (1 << i)) for i in range(size)]
        for s in range(1, min(cost, n + 1)):
            count = sum(x <= s for x in neighbors)
            hist[s][count] += 1
        one_change = mask.bit_count() in {1, size - 1}
        assert (cost > n and sum(x <= n for x in neighbors) == n + 1) == one_change
    for s in range(1, n + 1):
        assert max(hist[s]) == (n + 1 if s == n else 1)
    return dict(variables=n, tables=1 << size,
                rejected_by_number_of_repairs={s: dict(sorted(hist[s].items())) for s in range(1, n + 1)})


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Python assertions must be enabled.')
    print(json.dumps([test(n) for n in range(1, 5)], indent=2))
