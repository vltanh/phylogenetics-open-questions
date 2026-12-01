"""Independent exhaustive and exact-rational checks, not a proof substitute."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from forest_prior import ForestPrior, UnionFind, bell


def partitions(n):
    def visit(prefix, blocks):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        for color in range(blocks + 1):
            yield from visit(prefix + [color], max(blocks, color + 1))
    yield from visit([], 0)


def is_forest(n, edges):
    uf = UnionFind(n)
    return all(uf.join(u, v) for u, v in edges)


def check_one(n, edges):
    p = [Fraction((i % 5) + 1, 7) for i in range(len(edges))]
    model = ForestPrior(n, edges, p)
    ps = list(partitions(n))
    fibers = Counter(model.pattern(x) for x in ps)
    assert len(fibers) == 2 ** len(edges)
    for pattern, count in fibers.items():
        assert model.fiber_count(pattern) == count
        completions = {model.unrank_completion(pattern, j) for j in range(count)}
        assert completions == {x for x in ps if model.pattern(x) == pattern}
    assert sum(map(model.mass, ps)) == 1
    for i, target in enumerate(p):
        assert sum(model.mass(x) for x in ps if model.pattern(x)[i]) == target
    # Verify full joint edge law, stronger than marginal calibration.
    for pattern in fibers:
        assert sum(model.mass(x) for x in ps if model.pattern(x) == pattern) == model.pattern_mass(pattern)
    return len(ps), len(fibers)


def main():
    graphs = forests = partition_count = fiber_count = 0
    for n in range(1, 5):
        all_edges = list(combinations(range(n), 2))
        ps = list(partitions(n))
        for bits in product((False, True), repeat=len(all_edges)):
            edges = [e for e, bit in zip(all_edges, bits) if bit]
            patterns = {tuple(x[u] == x[v] for u, v in edges) for x in ps}
            assert (len(patterns) == 2 ** len(edges)) == is_forest(n, edges)
            graphs += 1
            if is_forest(n, edges):
                a, b = check_one(n, edges)
                forests += 1
                partition_count += a
                fiber_count += b
    # Larger connected and disconnected families; arbitrary size is proved on paper.
    for n in range(5, 8):
        cases = [[], [(i - 1, i) for i in range(1, n)],
                 [(0, i) for i in range(1, n)],
                 [((i - 1) // 2, i) for i in range(1, n)],
                 [(i - 1, i) for i in range(1, n) if i % 3]]
        for edges in cases:
            a, b = check_one(n, edges)
            forests += 1
            partition_count += a
            fiber_count += b
    # Endpoint probabilities, which are not handled by log-weight shortcuts.
    boundary = ForestPrior(4, [(0, 1), (1, 2), (2, 3)], [1, 0, Fraction(1, 3)])
    ps = list(partitions(4))
    assert sum(map(boundary.mass, ps)) == 1
    for j, p in enumerate(boundary.p):
        assert sum(boundary.mass(x) for x in ps if boundary.pattern(x)[j]) == p
    # A connected elicitation tree has Bell(k) completions after k cuts.
    for n in range(1, 10):
        m = ForestPrior(n, [(i - 1, i) for i in range(1, n)], [Fraction(1, 2)] * (n - 1))
        for bits in product((False, True), repeat=n - 1):
            assert m.fiber_count(bits) == bell(bits.count(False))
    # Jones' uncorrected fixed-tree product, n=3, p=1/2: normalized marginals 2/5.
    m = ForestPrior(3, [(0, 1), (1, 2)], [Fraction(1, 2)] * 2)
    ps = list(partitions(3))
    z = sum(m.pattern_mass(m.pattern(x)) for x in ps)
    assert z == Fraction(5, 4)
    for i in range(2):
        assert sum(m.pattern_mass(m.pattern(x)) / z for x in ps if m.pattern(x)[i]) == Fraction(2, 5)
    print(f"PASS: {graphs} graphs for the forest characterization; {forests} forests;")
    print(f"{partition_count} partition evaluations and {fiber_count} fibers checked exactly.")
    print("Normalization, full pattern laws, elicited marginals, Bell counts, endpoint probabilities,")
    print("and every rank of the uniform-completion sampler all agree with independent enumeration.")


if __name__ == "__main__":
    main()
