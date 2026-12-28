"""Exhaustive independent comparison for all 4 by 4 masks, and forest counts for 9 by 9."""
import itertools
import json


def edge(n, index):
    kind, pos = divmod(index,n*n)
    group, local = divmod(pos,n)
    if kind == 0:
        return 2*n, group
    if kind == 1:
        return 2*n, n+group
    return n+group, local


def forest(n, mask):
    find = list(range(2*n+1))
    for k in mask:
        a, b = edge(n, k)
        x, y = find[a], find[b]
        if x == y:
            return False
        find = [y if z == x else z for z in find]
    return True


def counts(n):
    ids = list(range(3*n*n))
    return [sum(1 for m in itertools.combinations(ids,k) if forest(n,m)) for k in range(2*n+1)]


def check_four():
    # A board is equivalent to a partition of the 16 cells into at most
    # four color classes. Instead of enumerating the 4^16 boards,
    # build one invalid witness for each unsafe set of ignored checks.
    n = 2
    def witness(omit):
        # Partition cells into equality classes by backtracking. Require
        # the clues in every retained group to be distinct.
        groups = [[4*i+j for j in range(4)] for i in range(4)]
        groups += [[4*i+j for i in range(4)] for j in range(4)]
        groups += [[4*(2*i+a)+2*j+b for a in range(2) for b in range(2)]
                   for j in range(2) for i in range(2)]
        mates = [set() for _ in range(16)]
        for index,cells in enumerate(groups):
            if index not in omit:
                for i in cells:
                    mates[i].update(j for j in cells if j < i)
        colors = []
        def search():
            i = len(colors)
            if i == 16:
                return any(len({colors[j] for j in cells}) != 4 for cells in groups)
            used = {colors[t] for t in mates[i]}
            for c in range(min(4,max(colors,default=-1)+2)):
                if c not in used:
                    colors.append(c)
                    if search():
                        return True
                    colors.pop()
            return False
        return search()
    by_size = [0]*13
    for mask in range(1<<12):
        omit = {i for i in range(12) if mask>>i & 1}
        ok = not witness(omit)
        assert ok == forest(2, sorted(omit)), mask
        by_size[len(omit)] += ok
    assert by_size[:5] == counts(2)
    return dict(masks=4096, by_omitted_count=by_size, safe=sum(by_size),
                unsafe=4096-sum(by_size))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Python assertions must be enabled.')
    four = check_four()
    nine = counts(3)
    print(json.dumps(dict(four_by_four=four, nine_by_nine_forest_counts=nine),indent=2))
