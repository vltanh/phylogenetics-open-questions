"""Independent edit-distance oracles and checks for the center and median constructions."""
from itertools import combinations, product

from center import Anchor, optimum, representatives, script, search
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
    for w, t in product(words(4), repeat=2):
        d = distance(w, t)
        assert script(w, t, d-1) is None
        edits = script(w, t, d)
        assert len(edits) == d
        x = list(w)
        for i, op, c in reversed(edits):
            x[i:i+(op != 'I')] = [] if op == 'D' else [c]
        assert ''.join(x) == t
    for family in subsets(words(2)):
        def radius(x):
            return max((distance(t, x) for t in family), default=0)
        best = min(map(radius, words(4)))
        r, x = optimum(family)
        assert r == best and radius(x) == r
        for cap in range(3):
            keep = representatives(family, cap)
            for y in words(4):
                assert (radius(y) <= cap) == all(distance(y, t) <= cap for t in keep)
    for family in [('aa', 'bb', 'ab'), ('αβγ', 'βγδ', 'γα'), ('', 'aaa', 'bbb')]:
        r, x = optimum(family)
        assert max(distance(t, x) for t in family) == r
        assert search(family, r-1) is None
    # Different symbols sharing one equality mask.
    rows = ['aba'] + ['a'+c+'a' for c in 'cdefgh']
    keep = representatives(rows, 1)
    assert len(keep) < len(rows)
    for x in rows + ['aa', 'aca', 'aac', 'ba', 'caa', 'abaδ']:
        assert all(distance(x, t) <= 1 for t in keep) == all(distance(x, t) <= 1 for t in rows)
    # Disjoint query neighbourhoods in a periodic segment and in distinct segments.
    for w, places in [('ab'*31000, (10000, 31000, 52000)),
                      (''.join(chr(i+256) for i in range(50000)), (2000, 24000, 46000))]:
        ctx = Anchor(w, 1)
        rows = [w[:i] + '!' + w[i+1:] for i in places]
        assert len({ctx.profile(script(w, s, 2))[0] for s in rows}) == 1
        keep = representatives([w]+rows, 1)
        assert rows[-1] not in keep
        assert search([w]+rows, 1) == w
        for q in (w, rows[-1], w[:-1], w[:places[1]] + w[places[1]+1:]):
            if all(script(t, q, 1) is not None for t in keep):
                assert script(rows[-1], q, 1) is not None
    # A comparison can change the number of periods across a moved deletion.
    w = 'ab'*31000
    ctx = Anchor(w, 2)
    a, b = 25400, 36400
    left = w[:a] + w[a+1:]
    right = w[:b] + w[b+1:]
    assert ctx.profile(script(w, left, 4))[0] == ctx.profile(script(w, right, 4))[0]
    for q in (w[2:], w+'ab', w[1:]+'b', '!' + w[1:]):
        if script(left, q, 2) is not None:
            assert script(right, q, 2) is not None


def median_checks():
    for k in (2, 3):
        V = range(3)
        for E in subsets(list(combinations(V, 2))):
            rows, threshold, b = instance(V, E, k)
            assert len(set(rows)) == len(rows)
            m = k+1
            base = m*len(rows) - m*b
            assert all(len(t) == m for t in rows)
            best = base
            for f in product(V, repeat=k):
                x = tuple(enumerate(f + (0,)))
                gain = sum(tuple(sorted(pair)) in E for pair in combinations(f, 2))
                costs = [distance(x, s) for s in rows]
                assert max(costs) == m and sum(costs) == base - gain
                best = min(best, sum(costs))
            assert (best <= threshold) == any(
                all(pair in E for pair in combinations(z, 2)) for z in combinations(V, k))
            for x in [(), rows[0], rows[-1], rows[0]*2, tuple(enumerate(range(k))),
                      ((0, 0),)*m, tuple(reversed(tuple(enumerate(range(m))))) ]:
                assert sum(distance(x, t) for t in rows) > base


if __name__ == '__main__':
    center_checks()
    median_checks()
    print('Edit scripts, centers, representative sets and clique scores agree with direct checks.')
