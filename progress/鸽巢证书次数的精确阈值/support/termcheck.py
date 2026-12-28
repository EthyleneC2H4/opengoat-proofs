import json
from itertools import combinations, product
from math import factorial


def match(S):
    return len({x[0] for x in S}) == len(S) == len({x[1] for x in S})


def trial(n):
    edges = list(product(range(n + 1), range(n)))

    def L(S):
        return factorial(n - len(S)) if match(S) else 0

    sizes = 0
    rows = 0
    for i in range(n):
        for sub in combinations(edges, i):
            S = frozenset(sub)
            for r in range(n + 1):
                assert sum(L(S | {(r, j)}) for j in range(n)) == L(S)
                rows += 1
            sizes += 1
    fs = list(product(range(n), repeat=n + 1))
    assert all(any(f[i] == f[k] for i, k in combinations(range(n + 1), 2)) for f in fs)
    return {"n": n, "sets": sizes, "row_checks": rows, "assignments": len(fs)}


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable Python assertions")
    print(json.dumps([trial(n) for n in range(1, 6)], indent=2))
