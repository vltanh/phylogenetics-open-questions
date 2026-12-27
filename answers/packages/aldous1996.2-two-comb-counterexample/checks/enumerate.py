"""Enumerate uniform marked orders and verify clades on actual unordered labelled trees."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import comb, factorial

MARK = -1


@cache
def least(tree):
    return tree[0] if len(tree) == 1 else least(tree[0])


def join(left, right):
    if left is None:
        return right
    if right is None:
        return left
    return (left, right) if least(left) < least(right) else (right, left)


def comb_tree(bottom_first):
    tree = None
    for leaf in bottom_first:
        tree = join(tree, (leaf,))
    return tree


def bicomb(word):
    k = word.index(MARK)
    return join(comb_tree(word[:k]), comb_tree(word[k + 1:][::-1]))


@cache
def analyze(tree):
    if len(tree) == 1:
        leaves = frozenset(tree)
        return leaves, {leaves}
    left, right = map(analyze, tree)
    leaves = left[0] | right[0]
    return leaves, left[1] | right[1] | {leaves}


@cache
def restrict(tree, survivors):
    if len(tree) == 1:
        return tree if tree[0] in survivors else None
    return join(*(restrict(x, survivors) for x in tree))


@cache
def law(n):
    return Counter(map(bicomb, permutations((MARK, *range(n)))))


def run(max_n=8):
    checks = 0
    for n in range(2, max_n + 1):
        weights = law(n)
        assert sum(weights.values()) == factorial(n + 1)
        for s in range(1, n):
            c = n - s
            survivors, group = frozenset(range(s)), frozenset(range(s, n))
            rest, joint = Counter(), Counter()
            for tree, weight in weights.items():
                observed = restrict(tree, survivors)
                rest[observed] += weight
                if group in analyze(tree)[1]:
                    joint[observed] += weight
            p_group = Fraction(1) if c == 1 else Fraction(2, comb(n + 1, c))
            assert set(joint) == set(rest) == set(law(s))
            for tree, small in law(s).items():
                assert rest[tree] * factorial(s + 1) == small * factorial(n + 1)
                assert joint[tree] == rest[tree] * p_group
                checks += 1
    balanced = join(join((0,), (1,)), join((2,), (3,)))
    giraffe = join((4,), balanced)
    assert Fraction(law(4)[balanced], factorial(5)) == Fraction(1, 15)
    assert law(5)[giraffe] == 0
    print(f"{checks} labelled clade/complement mass identities through {max_n} leaves;")
    print(f"{sum(factorial(n+1) for n in range(1,max_n+1)):,} marked orders enumerated.")
    print("Four-leaf labelled balanced witness 1/15; five-leaf giraffe witness 0.")


if __name__ == "__main__":
    run()
