"""Independent finite checks of the guard estimates and fresh-center construction."""
from functools import cache
from itertools import product

BLANK = '-'
SYMBOLS = 'a#*b-'


def table(kind):
    # The last two schemes exhibit zero-cost padding and a positive self-score.
    rep = lambda x: BLANK if kind != 'unit' and x == 'a' else x
    def score(x, y):
        v = int(rep(x) != rep(y))
        if kind == 'marker diagonal' and x == y == '#':
            return 2
        if kind == 'unused diagonal' and x == y == 'b':
            return 2
        return v
    for x, y, z in product(SYMBOLS, repeat=3):
        assert score(x, z) <= score(x, y) + score(y, z)
    return score


def aligner(cost):
    @cache
    def dist(xs, ys):
        if not xs:
            return sum(cost(BLANK, y) for y in ys)
        if not ys:
            return sum(cost(x, BLANK) for x in xs)
        return min(cost(xs[0], BLANK) + dist(xs[1:], ys),
                   cost(BLANK, ys[0]) + dist(xs, ys[1:]),
                   cost(xs[0], ys[0]) + dist(xs[1:], ys[1:]))
    return dist


def words(letters, maxlen):
    return [''.join(xs) for i in range(maxlen + 1) for xs in product(letters, repeat=i)]


def main():
    centers = words('a#*b', 3)
    tails = words('#*', 3)
    bounds = optimality = chain = 0
    for kind in ('unit', 'free padding', 'marker diagonal', 'unused diagonal'):
        score = table(kind)
        dist = aligner(score)
        for tail in tails:
            diagonal = sum(score(x,x) for x in tail)
            for h in range(4):
                guards = ['a' * i + tail for i in range(2*h+1)]
                # The non-guard strings are distinct and may charge their own match.
                others = ['b', 'b*'][:min(2,len(guards))]
                leaves = guards + others
                fresh = 'a' * (max(map(len,leaves)) + 1) + tail
                assert fresh not in leaves
                value = lambda c: sum(dist(c,x) for x in leaves)
                witness = value(fresh)
                for c in centers:
                    total = value(c)
                    assert h*(h+1)*score('a',BLANK) <= total
                    assert len(guards)*diagonal <= 2*total
                    bounds += 1
                    if score('a',BLANK) == 0 and diagonal == 0:
                        assert witness <= total
                        optimality += 1
                if diagonal == score('a','a') == 0:
                    for i, left in enumerate(guards):
                        for j, right in enumerate(guards):
                            assert dist(left,right) == abs(i-j)*score('a',BLANK)
                            chain += 1
    for k in range(1,9):
        for n in range(1,21):
            assert n+3*k+k*n < 5*n*(k+1)+1
    print(f'{bounds} bound checks, {optimality} fresh-center comparisons, '
          f'{chain} chain distances, 160 count checks passed.')


if __name__ == '__main__':
    main()
