"""Independent extrema checks over attachment masses and literal label positions."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from finite import fit, full_profile


def totals(k, n):
    if k == 1:
        yield (n,)
        return
    for head in range(n+1):
        for tail in totals(k-1, n-head):
            yield head, *tail


def unresolved(parents, masses):
    """Count triples whose earliest branching separates all three ways."""
    subtree = list(masses)
    for v in range(len(parents)-1, 0, -1):
        subtree[parents[v]] += subtree[v]
    resolved = sum(3 * subtree[v]**2 * (subtree[parents[v]] - subtree[v])
                   for v in range(1, len(parents)))
    return Fraction(subtree[0]**3 - resolved, subtree[0]**3)


def check_capacity(parents, masses):
    q = len(parents)
    u = unresolved(parents, masses)
    assert 0 < u <= 1
    if q % 2:
        assert u * ((q+1)//2)**2 >= 1
    else:
        h = q//2 - 1
        constant = u * (h*h + Fraction(9, 5)) - 1
        radical = u * Fraction(6*h, 5)
        assert radical >= 0 and (constant >= 0 or 5*radical**2 >= constant**2)


def labelled_positions(tree, prefix=()):
    if isinstance(tree, int):
        yield tree, prefix
    else:
        assert len(tree) >= 2
        for i, child in enumerate(tree):
            yield from labelled_positions(child, prefix + (i,))


def shared_depth(p, q):
    depth = 0
    while depth < min(len(p), len(q)) and p[depth] == q[depth]:
        depth += 1
    return depth


def deepest_pair(tree, n):
    positions = dict(labelled_positions(tree))
    assert set(positions) == set(range(n))
    displayed = set()
    for triple in combinations(range(n), 3):
        pairs = sorted((shared_depth(positions[u], positions[v]), u, v)
                       for u, v in combinations(triple, 2))
        if pairs[-1][0] > pairs[-2][0]:
            _, a, b = pairs[-1]
            c, = set(triple) - {a, b}
            displayed.add((a, b, c))
    return displayed


def parent_shape_table(n):
    """Generate finite tree leaf placements directly on topological parent arrays."""
    def tree_of(parents, off):
        def visit(v):
            return [visit(i) for i in range(v+1, len(parents)) if parents[i] == v] + off[v]
        return visit(0)

    for q in range(1, n):
        best = 0
        for ps in product(*(range(i) for i in range(1, q))):
            parents = (0, *ps)
            needs = [max(0, 2-ps.count(v)) for v in range(q)]
            if sum(needs) > n:
                continue
            for residual in totals(q, n - sum(needs)):
                counts = [a+b for a,b in zip(needs, residual)]
                off = []
                start = 0
                for a in counts:
                    off.append(list(range(start, start+a)))
                    start += a
                best = max(best, len(deepest_pair(tree_of(parents, off), n)))
        assert best == full_profile(n, q)[0]


def run():
    assert full_profile(1, 0) == (0, 0)
    assert full_profile(2, 1) == (0, [0, 1])
    for q in range(1, 7):
        for ps in product(*(range(i) for i in range(1, q))):
            for masses in totals(q, 5):
                check_capacity((0, *ps), masses)
    rng = Random(2026)
    for q in range(2, 17):
        for _ in range(60):
            parents = (0, *(rng.randrange(i) for i in range(1, q)))
            masses = [rng.randrange(11) for _ in range(q)]
            if sum(masses):
                check_capacity(parents, masses)
    for n in range(3, 9):
        parent_shape_table(n)
        for q in range(1, n):
            rows = [(*rng.sample(range(n), 3), Fraction(rng.randrange(9), rng.randrange(1, 9)))
                    for _ in range(10)]
            result = fit(n, q, rows)
            displayed = deepest_pair(result['tree'], n)
            actual = sum(w for a,b,c,w in rows if (min(a,b),max(a,b),c) in displayed)
            assert actual == Fraction(result['score'])
            assert actual >= Fraction(result['sharp_finite_fraction']) * sum(r[3] for r in rows)
    for n in range(3, 25):
        assert full_profile(n, 2)[0] == max(comb(m, 2)*(n-m) for m in range(2, n))
    print('Independent mass bounds, topological parent enumeration, and labelled triplet checks passed.')


if __name__ == '__main__':
    run()
