"""Exact leading constants for root-period families on all small rooted hosts."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache


@cache
def fork(a, b):
    return tuple(sorted((a, b)))


L = ()
C = fork(L, L)
H = fork(L, C)
G = fork(L, fork(C, H))


@cache
def deck(tree):
    if not tree:
        return frozenset([L])
    a, b = map(deck, tree)
    return a | b | {fork(x, y) for x in a for y in b}


I = deck(G)
small = I | {fork(a, b) for a in I for b in I}
sides = [deck(t) for t in (G, L, C, L)]


def profile(shapes):
    out = shapes - I
    blocked = dict.fromkeys(I, 0)
    for shape in out:
        if shape[0] in I and shape[1] not in I:
            blocked[shape[0]] += 1
        elif shape[1] in I and shape[0] not in I:
            blocked[shape[1]] += 1
    return shapes & small, len(out), {a: len(out)-k for a, k in blocked.items()}


def attach(state, side):
    present, n, x = state
    added = {fork(a, b) for a in side for b in present & I}
    gain = sum(x[a] for a in side) + len(added - I - present)
    return present | side | added, n + gain, {a: (0 if a in side else x[a]) + gain for a in I}


def period(state):
    for side in sides:
        state = attach(state, side)
    return state


def coefficient(tree):
    finite, n, x = period(period(profile(deck(tree))))
    assert finite == small
    gain = sum(x.values())
    f1, n1, x1 = period((finite, n, x))
    assert f1 == small and n1 == n + 8*gain and sum(x1.values()) == 65*gain
    return Fraction(gain, 8*65**2)


@cache
def trees(n):
    if n == 1:
        return (L,)
    return tuple(fork(x, y) for i in range(1, n//2+1)
                 for x in trees(i) for y in trees(n-i) if i != n-i or x <= y)


def text(t):
    return 'L' if t == L else '(' + text(t[0]) + ',' + text(t[1]) + ')'


def explicit_check():
    for n in range(1, 7):
        for seed in trees(n):
            shapes = deck(seed)
            state = profile(shapes)
            for side in sides*2:
                shapes = shapes | side | {fork(a, b) for a in side for b in shapes}
                state = attach(state, side)
                assert state == profile(shapes)


def main():
    opts = ArgumentParser()
    opts.add_argument('--max-leaves', type=int, default=12)
    args = opts.parse_args()
    explicit_check()
    print('Explicit deck and profile agree on every seed through six leaves and two periods.')
    best = {}
    for n in range(1,args.max_leaves+1):
        for t in trees(n):
            c = coefficient(t) / 65**(n//10)
            j = n % 10
            if j not in best or c > best[j][0]:
                best[j] = c, n, t
        print(f'Checked {len(trees(n))} unordered {n}-leaf seeds.', flush=True)
    if args.max_leaves == 15:
        expected = [293, 421, 677, 1061, 1573, 2285, 2733, 4421, 7085, 11765]
        assert [best[j][0] for j in range(10)] == [Fraction(v, 520) for v in expected]
    print('residue, lower bound, seed size, seed')
    for j,(c,n,t) in sorted(best.items()):
        print(j, c, n, text(t))


if __name__ == '__main__':
    main()
