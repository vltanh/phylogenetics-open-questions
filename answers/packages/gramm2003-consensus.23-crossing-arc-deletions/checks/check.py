from itertools import combinations, product
import random
from bands import build, solve, certificate
from solver import Word, crossing, minimum_cover, mixed, near_nested


def matchings(points):
    if not points:
        yield ()
        return
    a, *tail = points
    yield from matchings(tail)
    for i, b in enumerate(tail):
        for rest in matchings(tail[:i] + tail[i + 1:]):
            yield ((a, b),) + rest


def words(n, alphabet):
    for a in product(alphabet, repeat=n):
        for edges in matchings(list(range(n))):
            yield Word(a, edges)


def signatures(x, size):
    # Independent induced-subword encoding, including NONedges, with no solver calls.
    return {(tuple(x.letters[i] for i in s),
             tuple((i, j) in x.arcs for i, j in combinations(s, 2)))
            for s in combinations(range(len(x.letters)), size)}


def optimal(a, b):
    for size in range(min(len(a.letters), len(b.letters)), -1, -1):
        if signatures(a, size) & signatures(b, size):
            return size
    raise AssertionError


def check_graph(a, b, ka, kb, expected):
    pairs = solve(a, b, ka, kb)
    assert (pairs is not None) == expected, (a, b, ka, kb, expected, pairs)
    if pairs is None:
        return
    assert len(pairs) >= max(len(a.letters)-ka, len(b.letters)-kb)
    for i, u in pairs:
        assert a.letters[i] == b.letters[u]
    for (i, u), (j, v) in combinations(pairs, 2):
        assert i < j and u < v
        assert ((i, j) in a.arcs) == ((u, v) in b.arcs)


def bands():
    # Every selected subset gives a positive certificate, even across broken arcs.
    for edges in matchings(list(range(6))):
        a = Word((0, 1, 1, 0, 1, 0), edges)
        for keep in combinations(range(6), 4):
            b = a.restrict(keep)
            certificate(build(a, b, 2, 0), list(zip(keep, range(4))))
    # Force long regular regions on both sides of an interior gap.
    for n in (26, 41):
        a = Word(tuple(range(n)), tuple((i, i+n//2) for i in range(n//2)))
        for gap in (0, n//2, n-1):
            b = a.drop(gap)
            check_graph(a, b, 1, 0, True)
            check_graph(b, a, 0, 1, True)
            c = Word(b.letters, b.arcs[1:])
            check_graph(a, c, 1, 0, False)
            check_graph(c, a, 0, 1, False)
    print("Gap neighborhoods and induced arc checks passed.")


def check(a, b, length, optimum):
    ka, kb = len(a.letters) - length, len(b.letters) - length
    expected = length <= optimum
    check_graph(a, b, ka, kb, expected)
    assert near_nested(a, b, ka, kb) == expected, (a, b, length)
    if not crossing(b):
        assert mixed(a, b, ka, kb) == expected


if __name__ == '__main__':
    small = [w for n in range(5) for w in words(n, (0,))]
    count = 0
    for a, b in product(small, repeat=2):
        opt = optimal(a, b)
        for length in range(min(len(a.letters), len(b.letters)) + 1):
            check(a, b, length, opt)
            count += 1
    rng = random.Random(276179)
    pool = {n: list(matchings(list(range(n)))) for n in range(9)}
    def draw():
        n = rng.randrange(4, 9)
        return Word(tuple(rng.randrange(2) for _ in range(n)), rng.choice(pool[n]))
    for _ in range(700):
        a, b = draw(), draw()
        opt = optimal(a, b)
        ka, kb = rng.randrange(len(a.letters)+1), rng.randrange(len(b.letters)+1)
        check_graph(a, b, ka, kb, opt >= max(len(a.letters)-ka, len(b.letters)-kb))
        assert near_nested(a, b, ka, kb) == (opt >= max(len(a.letters)-ka, len(b.letters)-kb))
        for length in {opt, min(len(a.letters), len(b.letters), opt + 1)}:
            check(a, b, length, opt)
            count += 1
    import sys
    if "--exhaustive" in sys.argv:
        for a, b in product(words(4, (0, 1)), repeat=2):
            opt = optimal(a, b)
            for length in {opt, min(4, opt+1)}:
                check(a, b, length, opt)
                count += 1
    bands()
    cover_cases = 0
    for arc_set in pool[8]:
        word = Word((0,) * 8, arc_set)
        def noncrossing(edges):
            return all(not (i < u < j < v or u < i < v < j)
                       for (i, j), (u, v) in combinations(edges, 2))
        best = max(r for r in range(len(arc_set) + 1)
                   if any(noncrossing(s) for s in combinations(arc_set, r)))
        cover = minimum_cover(word)
        assert len(cover) == len(arc_set) - best and noncrossing(set(arc_set) - set(cover))
        cover_cases += 1
    print(f'{count} budget decisions agree with the independent subset oracle.')
    print(f'{cover_cases} minimum arc covers checked against all submatchings.')
