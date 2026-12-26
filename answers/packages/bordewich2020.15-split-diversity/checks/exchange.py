"""Recover exact sizes using a price oracle on nonempty selections."""

from fractions import Fraction
from itertools import combinations, product
from math import lcm
from random import Random

from verify import score, weak


def transfer(taxa, sides, a, b):
    """Move a component from the larger selection to the smaller one."""
    assert len(a) > len(b) > 0
    left, right = a - b, b - a
    links = set(product(left, right))
    # A side hit by both selections needs a link unless a common taxon hits it.
    blocks = [s for row in sides for s in (row, taxa - row)
              if s & a and s & b and not s & a & b]
    for link in sorted(links):
        links.remove(link)
        if any(not any(x in s and y in s for x, y in links) for s in blocks):
            links.add(link)
    graph = {x: set() for x in left | right}
    for x, y in links:
        graph[x].add(y)
        graph[y].add(x)
    assert all(len(g) <= 2 for g in graph.values())
    remaining = set(graph)
    while remaining:
        component = set()
        frontier = {min(remaining)}
        while frontier:
            v = frontier.pop()
            component.add(v)
            frontier.update(graph[v] - component)
        remaining -= component
        if len(component & left) > len(component & right):
            assert len(component & left) == 1 + len(component & right)
            return a ^ component, b ^ component
    raise AssertionError('missing component')


def recover(n, sides, weights, k, oracle):
    """The oracle maximizes scaled diversity minus the price times the size."""
    assert 1 <= k <= n and all(w >= 0 for w in weights)
    scale = lcm(*(Fraction(w).denominator for w in weights))
    scaled = [int(scale * Fraction(w)) for w in weights]
    eps = Fraction(1, n + 1)
    low, high = 0, sum(scaled)+1
    while low < high:
        p = (low + high)//2
        if len(oracle(scaled, p + eps)) <= k:
            high = p
        else:
            low = p+1
    b = oracle(scaled, low + eps)
    a = oracle(scaled, low - eps)
    assert 1 <= len(b) <= k <= len(a)
    taxa = set(range(n))
    while len(b) < k:
        _, b = transfer(taxa, sides, a, b)
    return b


def exercise(n, sides, weights, full):
    taxa = set(range(n))
    groups = [set(s) for j in range(1, n+1) for s in combinations(range(n), j)]
    values = [score(y, sides, weights) for y in groups]
    best = {j: max(v for y, v in zip(groups, values) if len(y) == j) for j in range(1, n+1)}
    assert all(2*best[j] >= best[j-1]+best[j+1] for j in range(2, n))
    tables = {}

    def brute(scaled, price):
        # Deliberately exponential, with no cardinality restriction.
        key = tuple(scaled)
        if key not in tables:
            tables[key] = [(y, score(y, sides, scaled)) for y in groups]
        return max(tables[key], key=lambda p: p[1]*price.denominator-len(p[0])*price.numerator)[0]

    for k in best:
        y = recover(n, sides, weights, k, brute)
        assert len(y) == k and score(y, sides, weights) == best[k]

    if full:
        for a, b in product(groups, repeat=2):
            if len(a) <= len(b):
                continue
            p, q = transfer(taxa, sides, a, b)
            assert len(p) == len(a)-1 and len(q) == len(b)+1
            assert a | b == p | q and a & b == p & q
            for row in sides:
                def value(t):
                    return int(bool(t & row and t - row))
                assert value(a) + value(b) <= value(p) + value(q)


def main():
    rng = Random(52141)
    small = [set(r) for j in range(1, 4) for r in combinations(range(1, 4), j)]
    for mask in product((0, 1), repeat=len(small)):
        sides = [s for s, keep in zip(small, mask) if keep]
        if weak(4, sides):
            exercise(4, sides, [rng.randint(0, 9) for _ in sides], True)
    for n in range(5, 10):
        for _ in range(6):
            sides = []
            for _ in range(80):
                row = {x for x in range(n) if rng.randrange(2)}
                if 0 < len(row) < n and weak(n, sides+[row]):
                    sides.append(row)
            exercise(n, sides, [Fraction(rng.randrange(11), rng.randrange(1, 6)) for _ in sides], False)
    exercise(7, [{0, 1, 2}, {2, 3}, {4, 5, 6}], [0, 0, 0], False)
    assert score(set(), [{0}], [1]) == score({0}, [{0}], [1]) == 0
    assert score({0, 1}, [{0}], [1]) == 1
    print('Quartet exchange, rational prices and exact size recovery passed.')


if __name__ == '__main__':
    main()
