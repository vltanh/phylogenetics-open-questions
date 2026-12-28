"""Exhaustive checks for the path decomposition and route lemmas."""
from fractions import Fraction as Q
from itertools import product, combinations
from functools import cache
from random import Random
from solve import solve, assignment


def verify(bags, unary, edges):
    pieces = solve(bags, unary, edges)
    m, p = len(unary), len(unary[0])

    def cost(a):
        slots = [unary[i][x] for i, x in enumerate(a)]
        slots += [table[a[i]][a[j]] for i, j, table in edges]
        return tuple(sum(map(Q, axis)) for axis in zip(*slots))

    lines = set(cost(a) for a in product(range(p), repeat=m))
    assert pieces[0][0] == 0
    for i, (start, line) in enumerate(pieces):
        who = list(assignment(line))
        assert len(who) == len(dict(who)) == m
        assert cost([dict(who)[v] for v in range(m)]) == (line.slope, line.intercept)
        if i:
            prev, old = pieces[i-1]
            assert prev < start and old.slope > line.slope
            assert old.at(start) == line.at(start)
        assert all(a*start + b >= line.at(start) for a, b in lines)
    assert pieces[-1][1].slope == min(a for a, _ in lines)
    return pieces


def allocation_checks():
    rng = Random(8711)
    z = (0, 0)
    test = verify([[0, 1]], [[(3, 0), (1, 4)], [(1, 0), (0, 9)]],
                  [(0, 1, [[z, (0, 2)], [(0, 1), z]])])
    assert [s for s, _ in test] == [0, Q(5, 2), 8]
    tie = verify([[0]], [[(1, 1), (2, 0), (0, 2), (3, 0), (1, 1)]], [])
    assert [s for s, _ in tie] == [0, 1]
    for bags in ([[0, 1], [1, 2], [2, 3], [3, 4]],
                 [[0], [0, 1, 2], [0, 1, 2], [1, 2, 3], [3, 4], []],
                 [[0, 1], [], [2], [2, 3], [2, 3, 4]]):
        for p in (2, 3):
            for rep in range(15):
                def entry():
                    return (Q(rng.randint(-6, 5), rng.randint(1, rep % 4 + 1)),
                            Q(rng.randint(-8, 8), rng.randint(1, 4)))
                unary = [[entry() for _ in range(p)] for _ in range(5)]
                pairs = sorted({(u, v) for bag in bags for u, v in combinations(bag, 2)})
                edges = [(v, u, [[entry() for _ in range(p)] for _ in range(p)])
                         for u, v in pairs]
                verify(bags, unary, edges)
    for bad in ([[0], [1], [0]], [[0]], [[1], [0]]):
        try:
            solve(bad, [[z], [z]], [(0, 1, [[z]])])
        except ValueError:
            continue
        raise AssertionError("invalid path decomposition")


def routing_checks():
    # An additive low bit for each arc makes different single paths distinct.
    rng = Random(9412)
    n = 8
    p = 3
    vertices = range(p)
    scale = 4 << (p*p*n)
    for seed in range(7):
        for t in range(-4, 6):
            w = [[[scale*(rng.randrange(-5, 6) + t*rng.randrange(-4, 5))
                   + (1 << (s*p*p+i*p+j)) for j in vertices]
                  for i in vertices] for s in range(n)]

            @cache
            def shortest(a, b, i, j):
                if b == a+1:
                    return w[a][i][j], (i, j)
                return min((w[a][i][l] + c, (i,) + path)
                           for l in vertices for c, path in [shortest(a+1, b, l, j)])

            def price(u, a, b):
                return sum(w[s][u[s]][u[s+1]] for s in range(a, b))

            def strong(x, y, a, b):
                return (price(x, a, b) + price(y, a, b) <
                        shortest(a, b, x[a], y[b])[0] + shortest(a, b, y[a], x[b])[0])

            paths = [shortest(0, n, i, j)[1] for i, j in product(vertices, repeat=2)]
            for x, y in combinations(paths, 2):
                if any(i == j for i, j in zip(x, y)):
                    continue
                # Two disjoint improvements would restore the original pairing.
                bad = [(a, b) for a, b in combinations(range(n+1), 2)
                       if not strong(x, y, a, b)]
                assert all(b > c for a, b in bad for c, d in bad)
                if strong(x, y, 0, n):
                    assert not bad
                for z in paths:
                    for u in (x, y):
                        same = [i for i in range(n+1) if u[i] == z[i]]
                        assert not same or same[-1] - same[0] + 1 == len(same)


if __name__ == "__main__":
    allocation_checks()
    routing_checks()
    print("Exact envelope, witness, contact and exchange checks passed.")
