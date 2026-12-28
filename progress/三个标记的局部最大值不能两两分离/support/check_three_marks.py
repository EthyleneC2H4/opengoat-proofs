"""Reproduce the finite check for AG(2,5), marks 3, 4, 5.

Uses the definitions of OpenGoat's six-mark question dae5485ed3a3 and
its published sibling bcc1da7ca12e. Run with Python 3.10 or newer.
https://opengoat.com/c/pnp/t/bcc1da7ca12ea5184ee4d993fb42d21f923e11b1f3d76e6dc12461db5f19c35b.json
"""
from itertools import product

MASKS = (
    34636833, 35719234, 37884036, 42213640, 50872848,
    69345793, 71581730, 76022852, 83921032, 68227344,
    138938625, 142643714, 151068708, 135413832, 136578192,
    276906113, 285345026, 269748740, 271061032, 272670800,
    553914433, 538452098, 539017476, 541132296, 545392688,
)
ALL_COLS = (1 << 30) - 1
ZERO_COLS = tuple(ALL_COLS ^ row for row in MASKS)
OPENING_ROWS = {0, 1, 5, 6, 13, 23}
OPENING_COLS = sum(1 << j for j in (2, 4, 7, 8, 12, 19, 23, 24, 28))
MARKS = ((14, 24), (17, 27), (20, 9))


def blocks():
    # For every maximal rectangle, its column set is the intersection of
    # exactly the zero sets of its rows. Build all intersections one row
    # at a time. Closing each one under rows recovers the unique maximal
    # rectangle with these columns, including those that omit row zero.
    intersections = {ALL_COLS}
    for zeros in ZERO_COLS:
        intersections |= {cols & zeros for cols in intersections}

    for cols in sorted(intersections):
        if not cols:
            continue
        rows = tuple(i for i, z in enumerate(ZERO_COLS) if z & cols == cols)
        if rows and 0 not in rows:
            yield rows, cols


def outside_opening(rows, cols):
    # Row-major encoding. A union is bitwise OR and its size is popcount.
    cells = 0
    for i in rows:
        new_cols = cols & ~OPENING_COLS if i in OPENING_ROWS else cols
        cells |= new_cols << (30 * i)
    return cells


def main():
    candidates = [[] for _ in MARKS]
    for rows, cols in blocks():
        for pool, (i, j) in zip(candidates, MARKS):
            if i in rows and cols & (1 << j):
                pool.append((outside_opening(rows, cols), rows, cols))

    maxima = [max(cells.bit_count() for cells, _, _ in pool) for pool in candidates]
    best = [[item for item in pool if item[0].bit_count() == m]
            for pool, m in zip(candidates, maxima)]
    print("Individual maxima", maxima, "number of optimizers", [len(p) for p in best])

    def union_size(triple):
        a, b, c = triple
        return (a[0] | b[0] | c[0]).bit_count()

    witness = max(product(*best), key=union_size)
    attained = union_size(witness)
    # A strict improvement would need every individual gain to exceed
    # attained minus the two other maxima. This pruning also covers choices
    # where one or more rectangles are individually suboptimal.
    competitive = [[item for item in pool if item[0].bit_count() + sum(maxima) - m > attained]
                   for pool, m in zip(candidates, maxima)]
    if any(union_size(t) > attained for t in product(*competitive)):
        raise AssertionError("A nonoptimal individual choice improves the joint bound")
    print("Largest distinct gain", attained, "loss", sum(maxima) - attained)
    for mark, (cells, rows, cols) in zip(MARKS, witness):
        print("Mark", mark, "rows", rows, "columns",
              tuple(j for j in range(30) if cols & (1 << j)), "gain", cells.bit_count())
    assert maxima == [54, 54, 54] and attained == 160


if __name__ == "__main__":
    main()

