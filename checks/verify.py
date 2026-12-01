from fractions import Fraction as F
from functools import cache
from math import comb


@cache
def shapes(n):
    if n == 1:
        return ((1, ()),)
    return tuple((n, (l, r)) for i in range(1, n)
                 for l in shapes(i) for r in shapes(n - i))


def weight(tree, survive):
    n, children = tree
    if not children:
        return F(1)
    return survive(n) * weight(children[0], survive) * weight(children[1], survive)


def main():
    tested = 0
    for n in range(1, 9):
        for tree in shapes(n):
            assert weight(tree, lambda _: F(4, 7)) == F(4, 7)**(n - 1)
            tested += 1
    # The natural equal-mass dislocation has visible rate 1-2^(1-m).
    rate = lambda m: 1-F(2, 2**m)
    s = lambda m: rate(m)/(1+rate(m))
    assert rate(3) == F(3, 2) * rate(2)
    quartet = shapes(4)
    def mass(t):
        n, ch = t
        if not ch:
            return F(1)
        return (F(comb(n, ch[0][0]), 2**n-2) * mass(ch[0]) * mass(ch[1]))
    assert sum(map(mass, quartet)) == 1
    b = sum(mass(t) for t in quartet if t[1][0][0] == 2)
    joint = {t: mass(t) * weight(t, s) for t in quartet}
    after = sum(p for t,p in joint.items() if t[1][0][0] == 2)/sum(joint.values())
    assert after == b*s(2)/(b*s(2)+(1-b)*s(3)) < b
    print(f"{tested} shapes checked. Equal-mass balanced quartet: {b} → {after}.")


if __name__ == "__main__":
    main()
