"""Exhaustive finite checks of the residual-count formula in the 180-point task."""
import json


def residual_counts(m, d):
    n = 2*m + d
    full = 1 << n
    value = []
    for assignment in range(full):
        left = assignment & ((1 << m) - 1)
        right = assignment >> (m+d)
        singles = (assignment >> m) & ((1 << d) - 1)
        value.append(int(bool((left & right) or singles)))
    maximum = 0
    for side in range(full):
        fixed = [x for x in range(full) if not x & ~side]
        remaining = [y for y in range(full) if not y & side]
        tables = {tuple(value[x|y] for y in remaining) for x in fixed}
        left = side & ((1 << m) - 1)
        right = side >> (m+d)
        singles = (side >> m) & ((1 << d) - 1)
        split = (left ^ right).bit_count()
        forced_true_possible = bool(singles or (left & right))
        predicted = (1 << split) + int(forced_true_possible)
        assert len(tables) == predicted
        assert len(tables) <= 2**m + 1
        maximum = max(maximum, len(tables))
        if side == (1 << (m + d)) - 1:
            assert len(tables) == 2**m + 1
    return {'pairs': m, 'singles': d, 'bipartitions': full, 'maximum': maximum}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Python assertions must be enabled.')
    print(json.dumps([residual_counts(m,d) for m in range(5) for d in (1,2)],indent=2))
