"""Independent finite check by minimax decision trees, without constructing the encoder."""

import json
from fractions import Fraction
from functools import cache
from itertools import product


def run(n):
    vs = list(product((0, 1), repeat=n))
    rest = list(product((-1, 0, 1), repeat=n))
    mask = {
        r: sum(
            1 << j
            for j, v in enumerate(vs)
            if all(a == -1 or a == b for a, b in zip(r, v))
        )
        for r in rest
    }
    ps = [
        Fraction(0),
        Fraction(1, 64),
        Fraction(1, 32),
        Fraction(1, 24),
        Fraction(1, 16),
        Fraction(1, 2),
        Fraction(1),
    ]

    @cache
    def depth(f, r):
        if (mask[r] & f) in (0, mask[r]):
            return 0
        return 1 + min(
            max(depth(f, r[:i] + (b,) + r[i + 1 :]) for b in (0, 1))
            for i in range(n)
            if r[i] == -1
        )

    count = 0
    for f in range(1 << len(vs)):
        # DNF width = max over 1-inputs of the minimum size of a monochromatic 1-subcube certificate.
        width = max(
            (
                min(
                    n - r.count(-1)
                    for r in rest
                    if (mask[r] >> j) & 1 and mask[r] & f == mask[r]
                )
                for j in range(len(vs))
                if (f >> j) & 1
            ),
            default=0,
        )

        for d in range(1, n + 2):
            by_star = [0] * (n + 1)
            for r in rest:
                if depth(f, r) >= d:
                    by_star[r.count(-1)] += 1
            for p in ps:
                pr = sum(
                    c * p**k * ((1 - p) / 2) ** (n - k)
                    for k, c in enumerate(by_star)
                    if c
                )
                assert (1 - p) ** d * pr <= (8 * p * width) ** d
                assert pr <= ((8 * width + 1) * p) ** d and pr <= (10 * p * width) ** d
                count += 1
    return {
        "n": n,
        "functions": 1 << len(vs),
        "restrictions": len(rest),
        "parameters": list(map(str, ps)),
        "checks": count,
    }


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable assertions")
    print(json.dumps([run(n) for n in range(4)], indent=2))
