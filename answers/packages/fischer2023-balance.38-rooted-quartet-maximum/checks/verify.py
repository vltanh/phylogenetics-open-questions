"""Check the formula against literal restrictions and the published recurrence."""

from functools import cache
from itertools import combinations, product
from math import comb


def fork(a, b):
    return "(" + min(a, b) + max(a, b) + ")"


@cache
def shapes(n):
    if n == 1:
        return ("x",)
    return tuple(sorted({fork(a, b) for i in range(1, n // 2 + 1)
                         for a, b in product(shapes(i), shapes(n - i))}))


def read_tree(symbols):
    if next(symbols) == "x":
        return None
    left, right = read_tree(symbols), read_tree(symbols)
    assert next(symbols) == ")"
    return left, right


def leaf_paths(tree, prefix=()):
    if tree is None:
        yield prefix
    else:
        for i, child in enumerate(tree):
            yield from leaf_paths(child, prefix + (i,))


def restriction(paths):
    if len(paths) == 1:
        return "x"
    sides = [[p[1:] for p in paths if p[0] == side] for side in (0, 1)]
    if not sides[0] or not sides[1]:
        return restriction(sides[0] or sides[1])
    return fork(*(restriction(s) for s in sides))


@cache
def balanced(n):
    return "x" if n == 1 else fork(balanced(n // 2), balanced((n + 1) // 2))


def correction(n):
    def cost(m):
        return m*m - 1 if m % 2 else 0

    total = 0
    for i in range(n.bit_length() - 1):
        width = 1 << i
        q, r = divmod(n, width)
        total += (width - r)*cost(q) + r*cost(q + 1)
    return 3*total


def maximum(n):
    poly = 3*n**4 - 14*n**3 + 21*n*n - 10*n
    result, leftover = divmod(poly - correction(n), 168)
    assert leftover == 0
    return result


def main():
    counter = 0
    quartet = fork(fork("x", "x"), fork("x", "x"))
    for n in range(1, 13):
        for shape in shapes(n):
            paths = tuple(leaf_paths(read_tree(iter(shape))))
            score = sum(restriction(subset) == quartet for subset in combinations(paths, 4))
            assert score <= maximum(n)
            assert (score == maximum(n)) == (shape == balanced(n))
            counter += 1
    values = [0, 0]
    for n in range(2, 20_001):
        a, b = n // 2, (n + 1) // 2
        values.append(values[a] + values[b] + comb(a, 2)*comb(b, 2))
        assert maximum(n) == values[n]
        assert 0 <= 5*correction(n) <= 24*n*n + 12*n*n.bit_length()
    n = 1
    for k in range(301):
        assert correction(1 << k) == 0
        assert 5*correction(n) == 24*n*(n-1)
        assert 5*correction(n+1) == 12*n*(n-1)
        n = 4*n+1
    print(f"{counter} literal tree shapes, 20,000 recurrence orders and 301 subsequence terms passed.")


if __name__ == "__main__":
    main()
