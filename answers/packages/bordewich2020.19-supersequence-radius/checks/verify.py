"""Independent edit-distance oracles and checks for the center and median constructions."""
from itertools import combinations, combinations_with_replacement, product

from center import Grid, script, search
from median import instance


def distance(s, t):
    row = list(range(len(t)+1))
    for i, c in enumerate(s):
        out = [i+1]
        for j, a in enumerate(t):
            out.append(min(out[-1]+1, row[j+1]+1, row[j]+(a != c)))
        row = out
    return row[-1]


def words(bound):
    return [''.join(w) for i in range(bound+1) for w in product('ab', repeat=i)]


def subsets(xs):
    for i in range(len(xs)+1):
        yield from combinations(xs, i)


def center_checks():
    for x, t in product(words(4), repeat=2):
        d = distance(x, t)
        assert script(x, t, d-1) is None
        for cap in range(d, 5):
            edits = script(x, t, cap)
            assert len(edits) == d and Grid(x, cap).write(edits) == t
    pool = words(4)
    cost = {(x, t): distance(x, t) for x in pool for t in words(2)}
    for rows in combinations_with_replacement(words(2), 3):
        for b in product(range(2), repeat=3):
            for t in range(3):
                for length in (None, 0, 1, 2, 3):
                    def good(x):
                        return ((length is None or length == len(x)) and
                                sum(cost[x, y] > cap for cap, y in zip(b, rows)) <= t)
                    got = search(rows, b, t, length)
                    assert (got is not None) == any(map(good, pool)), (rows, b, t, length)
                    assert got is None or good(got)
    assert search(['', ''], [0, 0], 2, 3) == 'aaa'
    assert search(['ab', 'ba'], [1, 1], length=3) in {'aba', 'bab'}
    for cap in (1, 2):
        for rows in combinations(words(3), 3):
            for length in (None, 2):
                examples = search(rows, [cap]*len(rows), length=length)

                def accepts(x):
                    return ((length is None or length == len(x))
                            and all(distance(x, y) <= cap for y in rows))
                assert any(map(accepts, words(3+cap))) == (examples is not None)
                assert examples is None or accepts(examples)
    # The middle symbols b and c have identical profiles relative to the anchor.
    grid = Grid('aaa', 1)
    profile = grid.profile([(1, 'P', 'b')])
    assert profile == grid.profile([(1, 'P', 'c')])
    rows = ['aaa', 'aca']
    traces = [script('aaa', t, 2) for t in rows]
    assert grid.branch('abc', profile, rows, [1, 0], 0, traces) == 'aca'


def transfer_checks():
    # Background repetition and disjoint segment groups exercise different moves.
    for w, places in [('ab'*120000, (58000, 100000, 168000)),
                      (''.join(chr(i+256) for i in range(55000)), (2000, 24000, 46000))]:
        grid = Grid(w, 1)
        paths = [[(i, 'P', '!')] for i in places]
        assert len(set(map(grid.profile, paths))) == 1
        for s in paths:
            assert script(w, grid.write(s), 1) == s
            for t in paths:
                if s != t:
                    assert script(grid.write(t), grid.write(s), 1) is None
                    assert grid.visible((0, 1, s[0][0]), s)
    grid = Grid('ab'*80000, 2)
    deletions = [[(i, 'D', None)] for i in (56000, 60000, 104000)]
    assert len(set(map(grid.profile, deletions))) == 1
    for t in (grid.w[2:], grid.w + 'ab', grid.w[1:]+'b', '!' + grid.w[1:]):
        row = script(grid.w, t, 4)
        for path in deletions:
            assert not grid.visible((0, 1, path[0][0]), row)
        within = [script(grid.write(s), t, 2) is not None for s in deletions]
        assert len(set(within)) == 1


def reduction_checks():
    for k in (2, 3):
        vertices = range(3)
        for edges in subsets(list(combinations(vertices, 2))):
            rows, threshold, b = instance(vertices, edges, k)
            m = k+1
            assert len(set(rows)) == len(rows) and all(len(t) == m for t in rows)
            assert distance(rows[-2], rows[-1]) == m
            base = m*len(rows) - m*b
            cover = m*len(rows) - threshold
            assert cover <= len(rows)
            best, most = base, 0
            for f in product(vertices, repeat=k):
                x = tuple(enumerate(f + (0,)))
                gain = sum(tuple(sorted(pair)) in edges for pair in combinations(f, 2))
                costs = [distance(x, s) for s in rows]
                hits = sum(d <= k for d in costs)
                assert max(costs) == m and sum(costs) == base - gain and hits == m*b + gain
                best = min(best, sum(costs))
                most = max(most, hits)
            clique = any(all(pair in edges for pair in combinations(z, 2))
                         for z in combinations(vertices, k))
            assert (best <= threshold) == clique == (most >= cover)
            for x in [(), rows[0], rows[-1], rows[0]*2, tuple(enumerate(range(k))),
                      ((0, 0),)*m, tuple(reversed(tuple(enumerate(range(m))))) ]:
                costs = [distance(x, t) for t in rows]
                assert sum(costs) > base and sum(d <= k for d in costs) < cover


if __name__ == '__main__':
    center_checks()
    print('Levenshtein budgets, length constraints and discarded occurrences passed.')
    transfer_checks()
    print('Long periodic and aperiodic comparisons passed.')
    reduction_checks()
    print('Clique rewards, radii, pairwise separation and coverage passed.')
