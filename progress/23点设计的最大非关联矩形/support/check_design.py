"""Check an explicit 23-point design using shifts of the nonzero squares."""

import json
from collections import Counter
from itertools import combinations
from math import comb


def span(words):
    values = {0}
    for row in words:
        values |= {w ^ row for w in values}
    return values


def points(mask):
    return [p for p in range(23) if mask & (1 << p)]


def construction():
    residues = {k * k % 23 for k in range(1, 23)}
    shifts = [sum(1 << ((a + t) % 23) for a in residues) for t in range(23)]
    blocks = sorted(a for a in span(shifts) if a.bit_count() == 7)
    assert len(blocks) == 253
    # Check the design property itself before computing the rank.
    repetitions = {}
    for s in range(1, 5):
        counts = Counter(a for b in blocks for a in combinations(points(b), s))
        assert len(counts) == comb(23, s)
        assert len(set(counts.values())) == 1
        repetitions[s] = next(iter(counts.values()))
    assert list(repetitions.values()) == [77, 21, 5, 1]
    pair_hist = Counter((a & b).bit_count() for a, b in combinations(blocks, 2))
    assert set(pair_hist) == {1, 3}
    for a in blocks:
        assert Counter((a & b).bit_count() for b in blocks if a != b) == {
            1: 112,
            3: 140,
        }
    # Independent rank check and an explicit injection for the lower bound.
    column_span = span(blocks)
    rank = len(column_span).bit_length() - 1
    assert len(column_span) == 1 << rank and rank == 12
    weights = Counter(word.bit_count() for word in column_span)
    assert min(i for i in weights if i) == 7
    assert {word for word in column_span if word.bit_count() == 7} == set(blocks)
    signatures = set()
    for triple in combinations(range(1, 23), 3):
        for marked in (0, 1):
            X = sum(1 << i for i in triple) + marked
            signature = sum(
                ((X & b).bit_count() % 2) << j for j, b in enumerate(blocks)
            )
            assert signature not in signatures
            signatures.add(signature)
    assert len(signatures) == 3080
    # A 253-bit mask keeps the blocks still disjoint from the chosen set.
    allowed = [
        sum(1 << j for j, block in enumerate(blocks) if not (block >> i) & 1)
        for i in range(23)
    ]
    fullest = [0] * 24
    sharp = Counter()

    def visit(start, size, available):
        count = available.bit_count()
        area = size * count
        assert area <= 240
        assert (area == 240) == (size in (2, 3))
        fullest[size] = max(fullest[size], count)
        if area == 240:
            sharp[size] += 1
        if not available:
            assert size > 3
            return 1 << (23 - start)
        checked = 1
        for i in range(start, 23):
            checked += visit(i + 1, size + 1, available & allowed[i])
        return checked

    covered = visit(0, 0, (1 << 253) - 1)
    assert covered == 1 << 23 and sharp == {2: 253, 3: 1771}
    return {
        "subsets_covered": covered,
        "max_disjoint_by_set_size": fullest,
        "maximizers_by_size": dict(sharp),
        "points": 23,
        "blocks": len(blocks),
        "block_size": 7,
        "covered_quadruples": comb(23, 4),
        "multiplicities": repetitions,
        "distinct_unordered_pairs_by_intersection": dict(sorted(pair_hist.items())),
        "column_span_size": len(column_span),
        "binary_rank": rank,
        "column_weights": dict(sorted(weights.items())),
        "distinct_signatures": len(signatures),
    }


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable Python assertions")
    print(json.dumps(construction(), indent=2))
