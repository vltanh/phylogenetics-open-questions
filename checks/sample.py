"""Representative constraints and minimal infeasible binary families."""

from collections import defaultdict
from itertools import combinations_with_replacement, product

from center import Grid, script
from verify import distance, subsets, words


def representatives(keys, limit):
    union, picked = set(), set()
    for i, labels in keys.items():
        if not labels:
            return {i}
        if union.isdisjoint(labels):
            picked.add(i)
            if len(picked) > limit:
                return picked
            union.update(labels)
    keep = set()
    for key in union:
        sub = {i: v-{key} for i, v in keys.items() if key in v}
        keep.update(representatives(sub, limit))
    return keep


def one(rows, caps, indices):
    if not indices:
        return set()
    first = min(indices)
    group = defaultdict(dict)
    w = rows[first]
    grid = Grid(w, 2*max(caps))
    for i in sorted(indices):
        path = script(w, rows[i], grid.r)
        if path is None:
            return {first, i}
        group[caps[i], grid.profile(path)][i] = set().union(
            *(grid.keys(j, e) for j, e in enumerate(path)))
    keep = {first}
    limit = 2*grid.r**2*(4*grid.g + 8*grid.h + 3)
    for sets in group.values():
        keep.update(representatives(sets, limit))
    return keep


def sample(rows, caps, t):
    left, keep = set(range(len(rows))), set()
    for _ in range(t+1):
        chosen = one(rows, caps, left)
        if not chosen:
            break
        keep.update(chosen)
        left.difference_update(chosen)
    return keep


def intersections():
    family = [set(x) for x in subsets(range(3))]
    for group in subsets(family):
        keys = dict(enumerate(group))
        b = max(map(len, group), default=0)
        for d in range(4):
            sample_ids = representatives(keys, d)
            assert len(sample_ids) <= (1+b*d)**b
            for query in family:
                if len(query) <= d and any(q.isdisjoint(query) for q in group):
                    assert any(keys[i].isdisjoint(query) for i in sample_ids)
    pool = words(2)
    for rows in combinations_with_replacement(pool, 4):
        for caps in [(0, 0, 0, 0), (1, 1, 1, 1), (0, 1, 2, 1)]:
            for t in range(3):
                chosen = sample(rows, caps, t)
                for x in pool + ['abaa', 'δ', 'αβ']:
                    bad = {i for i, row in enumerate(rows) if distance(row, x) > caps[i]}
                    assert min(t+1, len(bad)) == min(t+1, len(bad & chosen))
    assert len(sample(['a']*70, [1]*70, 4)) == 5


def obstruction():
    for r in range(5):
        cube = list(product('01', repeat=r+1))

        def encode(x):
            margin = '0'*(2*r)
            return ''.join(margin + v + margin for v in x)

        rows = list(map(encode, cube))
        for j, row in enumerate(rows):
            misses = [i for i, y in enumerate(rows) if distance(row, y) > r]
            assert misses == [len(cube)-1-j]
        for x in words(4) + ['1'*(4*r+1), '??1', rows[0][1:], rows[-1] + '111']:
            centers = [i*(4*r+1)+2*r for i in range(r+1)]
            opposite = encode('0' if '1' in x[i-r:i+r+1] else '1' for i in centers)
            assert distance(x, opposite) > r


if __name__ == '__main__':
    intersections()
    obstruction()
    print('Representatives, capped failure counts and binary obstruction checks passed.')
