"""Independent check by enumerating unlabelled rooted shapes and counting removable clades."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb, factorial

LEAF = "x"


@cache
def shapes(n):
    if n == 1:
        return (LEAF,)
    return tuple(sorted({branch(t, u) for i in range(1, n // 2 + 1)
                         for t in shapes(i) for u in shapes(n - i)}))


def branch(t, u):
    return "(" + min(t, u) + max(t, u) + ")"


@cache
def children(t):
    word = t[1:-1]
    depth = 0
    for k, char in enumerate(word, 1):
        depth += (char == "(") - (char == ")")
        if depth == 0:
            return word[:k], word[k:]
    raise ValueError(t)


def size(t):
    return t.count(LEAF)


@cache
def remove(t, count):
    if size(t) == count:
        return ("",)
    if size(t) < count or t == LEAF:
        return ()
    left, right = children(t)
    return (tuple(branch(z, right) if z else right for z in remove(left, count))
            + tuple(branch(left, z) if z else left for z in remove(right, count)))


def odd(n):
    return factorial(2 * n) // (2 ** n * factorial(n))


def prescribed(law, i, j):
    n = i + j
    if law == "comb":
        return F(1) if n == 2 else F(int(min(i, j) == 1), n)
    if law == "pda":
        return F(odd(i - 1) * odd(j - 1), odd(n - 1))
    if law == "yule":
        return F(2, (n - 1) * comb(n, i))
    # Equal interval splitting, the infinite-beta case in Aldous (1996).
    return F(2, 2**n - 2)


@cache
def probability(law, t):
    if t == LEAF:
        return F(1)
    left, right = children(t)
    i, j = size(left), size(right)
    mult = comb(i + j, i)
    if left == right:
        mult //= 2
    return prescribed(law, i, j) * mult * probability(law, left) * probability(law, right)


def projection(law, n, c):
    joint = Counter()
    for t in shapes(n):
        for rest in remove(t, c):
            joint[rest] += probability(law, t) / comb(n, c)
    return joint


def main():
    tests = 0
    for law in ("comb", "pda", "yule"):
        for n in range(2, 11):
            assert sum(probability(law, t) for t in shapes(n)) == 1
            for c in range(1, n):
                joint = projection(law, n, c)
                total = sum(joint.values())
                for t in shapes(n - c):
                    assert joint[t] == total * probability(law, t)
                    tests += 1
    balanced = branch(branch(LEAF, LEAF), branch(LEAF, LEAF))
    cherries = projection("trie", 6, 2)
    assert cherries[balanced] != sum(cherries.values()) * probability("trie", balanced)
    mixed = [projection(law, 6, 2) for law in ("comb", "pda", "yule")]
    assert [sum(x.values()) for x in mixed] == [F(1, 15), F(1, 9), F(2, 15)]
    print(f"{tests} exact clade/complement checks through ten leaves. Trie obstruction and cherry probabilities verified.")


if __name__ == "__main__":
    main()
