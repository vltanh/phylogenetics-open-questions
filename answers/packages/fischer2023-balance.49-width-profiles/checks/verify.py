"""Compare the two transfers with direct plane-tree enumeration and Yule growth."""
from collections import Counter
from width import width_law, uniform_cdf, split_cdf, moments


def grafts(tree):
    if tree == ():
        yield ((), ())
        return
    a, b = tree
    for t in grafts(a):
        yield (t, b)
    for t in grafts(b):
        yield (a, t)


def width(tree):
    level = [tree]
    best = 0
    while level:
        best = max(best, len(level))
        level = [child for parent in level for child in parent]
    return best


if __name__ == "__main__":
    trees = Counter({(): 1})
    for n in range(1, 12):
        uniform, yule = Counter(), Counter()
        for tree, ways in trees.items():
            w = width(tree)
            uniform[w] += 1
            yule[w] += ways
        assert uniform == width_law(n, "uniform") and yule == width_law(n, "yule")
        if n < 11:
            new = Counter()
            for tree, ways in trees.items():
                for child in grafts(tree):
                    new[child] += ways
            trees = new
    for n in range(2, 21):
        for cap in range(0, n // 2 + 1):
            assert uniform_cdf(n, cap) == split_cdf(n, cap, "uniform")
    for model in ("yule", "uniform"):
        for n in (4, 10, 14, 20):
            print(model, n, *moments(width_law(n, model)))
