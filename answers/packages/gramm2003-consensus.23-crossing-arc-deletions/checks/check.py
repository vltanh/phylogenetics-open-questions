from itertools import combinations, product
import random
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


def check(a, b, length, optimum):
    ka, kb = len(a.letters) - length, len(b.letters) - length
    expected = length <= optimum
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
        for length in {opt, min(len(a.letters), len(b.letters), opt + 1)}:
            check(a, b, length, opt)
            count += 1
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
