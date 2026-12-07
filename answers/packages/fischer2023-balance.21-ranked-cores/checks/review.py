"""Compare the count and ranked-core formulas with the published score and slot orbits."""
from collections import defaultdict
from math import comb

from check import direct_counts, levels, perfect_core_row, ranked


def minimum_score(n):
    """Integer triangle-wave sum in Coronado et al., Theorem 3."""
    total = 0
    for j in range(1, (n - 1).bit_length()):
        period = 1 << j
        residue = n % period
        total += min(residue, period - residue)
    return total


def score_count_table(limit):
    scores = [minimum_score(n) for n in range(limit + 1)]
    counts = [0, 1]
    for n in range(2, limit + 1):
        count = 0
        for a in range(1, n // 2 + 1):
            b = n - a
            if scores[a] + scores[b] + b - a != scores[n]:
                continue
            count += counts[a] * counts[b] if a < b else comb(counts[a] + 1, 2)
        counts.append(count)
    return scores, counts


def mark_shape(height, marks):
    """Canonical planted shape, compressed tagged core, and Colless score."""
    def visit(h, bits):
        if h == 0:
            return (1 if bits else 0), (() if bits else None), 0
        half = 1 << (h - 1)
        mask = (1 << half) - 1
        left, right = bits & mask, bits >> half
        x, core_x, score_x = visit(h - 1, left)
        y, core_y, score_y = visit(h - 1, right)
        if core_x is None or core_y is None:
            core = core_x if core_y is None else core_y
        else:
            core = (height - h, *sorted((core_x, core_y)))
        return tuple(sorted((x, y), key=repr)), core, score_x + score_y + abs(left.bit_count() - right.bit_count())

    return visit(height, marks)


def normalized_core(tree, rank):
    if not tree:
        return ()
    level, left, right = tree
    return (rank[level], *sorted((normalized_core(left, rank), normalized_core(right, rank))))


def audit_orbits(h, scores, counts):
    by_offset = defaultdict(dict)
    for x in range(1 << (1 << h)):
        s = x.bit_count()
        shape, core, score = mark_shape(h, x)
        if score != scores[(1 << h) + s]:
            continue
        if core is None:
            datum = (), ()
        else:
            occupied = tuple(sorted(levels(core)))
            datum = occupied, normalized_core(core, dict(zip(occupied, range(len(occupied)))))
        old = by_offset[s].setdefault(shape, datum)
        assert old == datum
    assert set(by_offset) == set(range((1 << h) + 1))
    for s, shapes in by_offset.items():
        assert len(shapes) == counts[(1 << h) + s]
        if s:
            expected = sum(comb(h, j) * sum(len(levels(c)) == j for c in ranked(s, 0, j))
                           for j in range(min(h, s - 1) + 1))
            assert len(set(shapes.values())) == len(shapes) == expected


def run():
    scores, counts = score_count_table(1024)
    assert (scores, counts) == direct_counts(1024)
    for h in range(5):
        audit_orbits(h, scores, counts)
    for k in range(12):
        for m in range(9):
            a, b = perfect_core_row(m, k)[k], perfect_core_row(m + 1, k)[k]
            assert a * a <= 2 * b
            assert (k + 1) * b <= (k + 1)**2 * a * a
    print('Published triangle-wave scores, exact mark orbits, and dyadic bound inequalities passed.')


if __name__ == '__main__':
    run()
