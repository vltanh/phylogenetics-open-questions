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


def check_recalibration():
    from forest_prior import recalibrate, glue

    def rejected(call):
        try:
            call()
        except ValueError:
            return
        raise AssertionError("invalid law accepted")

    states = list(partitions(4))
    edges = list(combinations(range(4), 2))
    for mask in product((False, True), repeat=len(edges)):
        def project(x):
            return tuple(x[i] == x[j] for (i, j), keep in zip(edges, mask) if keep)
        base = {x: Fraction(i, 7) for i, x in enumerate(states)}
        observed = {project(x) for x in states if base[x]}
        law = {a: Fraction(1, len(observed)) for a in observed}
        calibrated = recalibrate(base, project, law)
        assert sum(calibrated.values()) == 1 and calibrated[states[0]] == 0
        for a in observed:
            fiber = [x for x in states if project(x) == a]
            assert sum(calibrated[x] for x in fiber) == law[a]
            for x, y in combinations(fiber, 2):
                assert calibrated[x] * base[y] == calibrated[y] * base[x]
    rejected(lambda: recalibrate(base, project, {project(states[0]): 1}))
    rejected(lambda: recalibrate(base, project, {(True, False, False, True, False, False): 1}))
    rejected(lambda: recalibrate({0: -1}, str, {"0": 1}))
    rejected(lambda: recalibrate({0: 1}, str, {"0": 2}))

    def restrict(p, bag):
        return frozenset(b & bag for b in p if b & bag)

    def push(law, bag):
        weights = Counter()
        for p, mass in law.items():
            weights[restrict(p, bag)] += mass
        return dict(weights)

    def blocks(x):
        return frozenset(frozenset(i for i, c in enumerate(x) if c == j) for j in set(x))

    pts = [blocks(x) for x in partitions(5)]
    total = sum(range(1, len(pts) + 1))
    law = {p: Fraction(i, total) for i, p in enumerate(pts, 1)}
    bags = [set(comb) for i in range(6) for comb in combinations(range(5), i)]
    for l in bags:
        for r in bags:
            left, right = push(law, l), push(law, r)
            result = glue(left, right)
            assert sum(result.values()) == 1
            assert push(result, l) == left and push(result, r) == right
    # Pair marginals alone on the intersection need not determine its law.
    split = {blocks([0, 0, 0]): Fraction(1, 3), blocks([0, 1, 2]): Fraction(2, 3)}
    pairs = {blocks(x): Fraction(1, 3) for x in [(0, 0, 1), (0, 1, 0), (1, 0, 0)]}
    assert all(push(split, set(e)) == push(pairs, set(e)) for e in combinations(range(3), 2))
    rejected(lambda: glue(split, pairs))
    rejected(lambda: glue({}, pairs))
    rejected(lambda: glue({frozenset([frozenset()]): 1}, pairs))


def main():
    check_recalibration()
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
