"""Small exact checks for the matching and recoding examples in the draft."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
from random import Random


@cache
def trees(n):
    if n == 3:
        return (((0, -1), (1, -1), (2, -1)),)
    out = []
    for edges in trees(n - 1):
        for a, b in edges:
            new = 2 - n
            kept = tuple(edge for edge in edges if edge != (a, b))
            out.append(kept + ((a, new), (b, new), (n - 1, new)))
    return tuple(out)


def adjacency(edges):
    result = {}
    for a, b in edges:
        result.setdefault(a, set()).add(b)
        result.setdefault(b, set()).add(a)
    return result


def splits(edges, x):
    adj = adjacency(edges)
    result = set()
    for a, b in edges:
        seen = {b}
        todo = [a]
        while todo:
            v = todo.pop()
            if v not in seen:
                seen.add(v)
                todo.extend(adj[v] - seen)
        left = (seen - {b}) & x
        right = x - left
        if min(len(left), len(right)) >= 2:
            result.add(frozenset((frozenset(left), frozenset(right))))
    return result


def projection(family, y):
    result = set()
    for split in family:
        sides = [side & y for side in split]
        if min(map(len, sides)) >= 2:
            result.add(frozenset(sides))
    return result


def split_of(pair, taxa):
    return frozenset((pair, taxa - pair))


def fitch(edges, site):
    adj = adjacency(edges)

    def rooted_score(v, parent):
        if v >= 0:
            return {site[v]}, 0
        (a, ls), (b, rs) = [rooted_score(u, v) for u in adj[v] if u != parent]
        common = a & b
        return (common or a | b), ls + rs + int(not common)

    u, v = edges[0]
    a, ls = rooted_score(u, v)
    b, rs = rooted_score(v, u)
    return ls + rs + int(not (a & b))


def best_matching(taxa, weights):
    @cache
    def optimum(available):
        if not available:
            return 0
        a = min(available)
        rest = available - {a}
        return max(
            [optimum(rest)]
            + [weights[frozenset((a, b))] + optimum(rest - {b})
               for b in rest if frozenset((a, b)) in weights]
        )

    return optimum(taxa)


def check_topology_constraints():
    cases = 0
    rng = Random(825)
    for n in (5, 6, 7):
        x = frozenset(range(n))
        pairs = [frozenset(pair) for pair in combinations(x, 2)]
        families = [splits(tree, x) for tree in trees(n)]
        for _ in range(45):
            sigma = {s for s in rng.choice(families) if rng.random() < 0.65}
            y = frozenset(rng.sample(sorted(x), rng.randrange(3, n + 1)))
            partial = projection(rng.choice(families), y)
            feasible = [i for i, f in enumerate(families)
                        if sigma <= f and projection(f, y) == partial]
            assert bool(feasible) == (projection(sigma, y) <= partial)
            if not feasible:
                continue
            weights = {pair: rng.randrange(1, 8) for pair in pairs}

            def allowed(pair):
                cut = split_of(pair, x)
                return (all(any(not (a & b) for a in cut for b in s) for s in sigma)
                        and projection([cut], y) <= partial)

            bound = 2 * sum(weights.values()) - best_matching(
                x, {pair: weights[pair] for pair in pairs if allowed(pair)})
            optimum = min(sum(w * fitch(trees(n)[i], tuple(a in p for a in x))
                              for p, w in weights.items()) for i in feasible)
            assert bound == optimum
            cases += 1
    return cases


def check_binary_and_ternary_examples():
    x = frozenset(range(6))
    matching = tuple(frozenset({i, i + 3}) for i in range(3))
    block = tuple(i < 3 for i in range(6))
    assert min(
        4 * fitch(tree, block) + sum(fitch(tree, tuple(i in p for i in range(6)))
                                     for p in matching)
        for tree in trees(6)
    ) == 10

    pairs = [frozenset(pair) for pair in combinations(x, 2)]
    matchings = [m for m in combinations(pairs, 3) if len(set.union(set(), *m)) == 6]
    assert len(matchings) == 15
    sites = [tuple(next(label for label, pair in enumerate(m) if i in pair)
                   for i in range(6)) for m in matchings]
    weights = {pair: Fraction(sum(pair in m for m in matchings), 2) for pair in pairs}
    bound = 2 * sum(weights.values()) - best_matching(x, weights)
    assert bound == Fraction(81, 2)
    assert min(sum(fitch(tree, site) for site in sites) for tree in trees(6)) >= bound


def check_fractional_star():
    for m in range(1, 31):
        for k in range(1, m + 1):
            mass = Fraction(1, comb(m - 1, k - 1))
            assert comb(m - 1, k - 1) * mass == 1
            value = m + comb(m, k) * mass * (k - 1)
            assert value == 2 * m - Fraction(m, k)
            assert (2 * m - 1) - value == Fraction(m, k) - 1


if __name__ == "__main__":
    feasible_cases = check_topology_constraints()
    check_binary_and_ternary_examples()
    check_fractional_star()
    print(f"Checked 135 constrained instances ({feasible_cases} feasible), both"
          " six-taxon examples, and 465 fractional star certificates.")
