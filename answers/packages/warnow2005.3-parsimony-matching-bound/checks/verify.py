"""Independent tree enumeration, Fitch scores and rational matching certificates."""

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
    optimum = min(sum(fitch(tree, site) for site in sites) for tree in trees(6))
    assert optimum == 50 and optimum >= bound


def check_fractional_star():
    for m in range(1, 31):
        for k in range(1, m + 1):
            mass = Fraction(1, comb(m - 1, k - 1))
            assert comb(m - 1, k - 1) * mass == 1
            value = m + comb(m, k) * mass * (k - 1)
            assert value == 2 * m - Fraction(m, k)
            assert (2 * m - 1) - value == Fraction(m, k) - 1


def dual(taxa, weights, price, fee):
    """Check vertex and odd-set prices and return their exact objective."""
    assert set(price) == taxa and all(v >= 0 for v in price.values())
    for group, z in fee.items():
        assert group <= taxa and len(group) % 2 == 1 and z >= 0
    for edge, w in weights.items():
        assert edge <= taxa and len(edge) == 2
        assert w <= sum(price[x] for x in edge) + sum(
            z for group, z in fee.items() if edge <= group)
    return sum(price.values()) + sum(((len(group)-1)//2) * z for group, z in fee.items())


def mixed_certificate(taxa, weights, sites, discounts, prices, fee):
    """Use uniform payments and a vertex price on the smaller side of each site."""
    adjusted = weights.copy()
    for side, w in sites.items():
        assert side <= taxa and 2 <= len(side) <= len(taxa) - 2 and w >= 0
        if 2 * len(side) > len(taxa):
            side = taxa - side
        unit = Fraction(w, len(side))
        charges = {p: unit if len(p & side) == 1 else 0 for p in weights}
        seat = {x: unit if x in side else 0 for x in taxa}
        assert dual(taxa, charges, seat, {}) <= w
        for edge, amount in charges.items():
            adjusted[edge] -= amount
    assert adjusted == discounts
    upper = dual(taxa, adjusted, prices, fee)
    assert best_matching(taxa, adjusted) == upper
    return 2 * sum(weights.values()) + sum(sites.values()) - upper


def crossing_certificate(taxa, weights, sites, shift, prices, fee):
    """Price all crossing cherries and certify the shifted matching objective."""
    assert shift >= 0
    if shift:
        assert set(weights) == {frozenset(p) for p in combinations(taxa, 2)}
    adjusted = {p: w + shift for p, w in weights.items()}
    for side, w in sites.items():
        a = min(len(side), len(taxa - side))
        assert side <= taxa and a >= 2 and w >= 0
        for p in weights:
            if len(p & side) == 1:
                adjusted[p] -= w * Fraction(a - 1, a)
    upper = dual(taxa, adjusted, prices, fee)
    if len(taxa) <= 8:
        assert best_matching(taxa, adjusted) == upper
    return 2 * sum(weights.values()) + sum(sites.values()) + 2 * shift - upper


def check_mixed_examples():
    taxa = frozenset(range(6))
    half = frozenset(range(3))
    one_half = dict.fromkeys(taxa, Fraction(1, 2))
    zero = dict.fromkeys(taxa, 0)
    odd = {half: 1, taxa - half: 1}
    pairs = [frozenset(pair) for pair in combinations(sorted(taxa), 2)]
    triangles = {p: 1 for p in pairs if len(p & half) != 1}
    unit = dict.fromkeys(pairs, 1)
    residual = {frozenset(t): 1 for t in combinations(sorted(taxa), 3) if 0 in t}
    crossing = {frozenset((i, i+3)): 1 for i in half}
    scenarios = (
        ("triangles", triangles, {}, triangles, zero, odd, 0, (10, 10, 10, 10)),
        ("block", crossing, {half: 3}, dict.fromkeys(crossing, 0), zero, {}, 0, (6, 9, 9, 9)),
        ("balanced", dict.fromkeys(pairs, 3), residual, unit, one_half, {}, 1, (91, 97, 102, 105)),
        ("signed", unit, residual, dict.fromkeys(pairs, -1), zero, {}, 3, (37, 40, 46, 51)),
    )
    for name, weights, sites, adjusted, price, fee, shift, target in scenarios:
        base = 2 * sum(weights.values()) + sum(sites.values()) - best_matching(taxa, weights)
        lower = mixed_certificate(taxa, weights, sites, adjusted, price, fee)
        columns = [(tuple(i in p for i in sorted(taxa)), w)
                   for p, w in list(weights.items()) + list(sites.items())]
        exact = min(sum(w * fitch(tree, col) for col, w in columns) for tree in trees(6))
        bound = crossing_certificate(taxa, weights, sites, shift, zero, fee)
        assert (base, lower, bound, exact) == target
        assert base <= lower <= bound <= exact
        print(f"{name}: separate {base}, coupled {lower}, shifted {bound}, optimum {exact}")


def check_change_model():
    """Compare the parity minimum over edge subsets with direct Fitch recursion."""
    for n in range(5, 7):
        taxa = frozenset(range(n))
        masks = {frozenset(z): sum(1 << x for x in z)
                 for j in range(n + 1) for z in combinations(sorted(taxa), j)}
        for tree in trees(n):
            family = splits(tree, taxa)
            cherries = {p for split in family for p in split if len(p) == 2}
            assert len(cherries) >= 2
            oriented = [min(e, key=masks.__getitem__) for e in family]
            oriented.extend(frozenset((x,)) for x in taxa)
            costs = {0: 0, masks[taxa]: 0}
            for edge in oriented:
                updated = costs.copy()
                for m, cost in costs.items():
                    key = m ^ masks[edge]
                    updated[key] = min(updated.get(key, cost + 1), cost + 1)
                costs = updated
            for s, mask in masks.items():
                assert costs[mask] == fitch(tree, tuple(i in s for i in sorted(taxa)))
                a = min(len(s), n - len(s))
                k = sum(len(s & p) == 1 for p in cherries)
                assert k <= a and costs[mask] >= k + int(k < a)
                if a >= 2:
                    assert a * (costs[mask] - 1) >= k * (a - 1)


def block_tree(m, display_block):
    """Join balanced subtrees by an edge, suppressing the root."""
    edges = []

    def subtree(leaves):
        if len(leaves) == 1:
            return leaves[0]
        h = len(leaves) // 2
        left, right = subtree(leaves[:h]), subtree(leaves[h:])
        parent = -(1 + len(edges) // 2)
        edges.extend(((parent, left), (parent, right)))
        return parent

    order = list(range(2 * m))
    if not display_block:
        order = [j for i in range(m) for j in (i, i + m)]
    cut = m if display_block else 2 * (m // 2)
    left = subtree(order[:cut])
    right = subtree(order[cut:])
    edges.insert(0, (left, right))
    return edges


def check_block_optimum():
    for m in (3, 4, 512):
        taxa = frozenset(range(2 * m))
        side = frozenset(range(m))
        weights = {frozenset((i, i + m)): 1 for i in side}

        def lengths(tree):
            pair_score = sum(fitch(tree, tuple(i in p for i in range(2 * m))) for p in weights)
            block_score = fitch(tree, tuple(i in side for i in range(2 * m)))
            return pair_score, block_score

        candidates = [lengths(block_tree(m, b)) for b in (True, False)]
        assert candidates == [(2 * m, 1), (m, m)]
        scores = [lengths(t) for t in trees(2 * m)] if m == 3 else candidates
        for w in (0, 1, Fraction(m, m - 1), 2, m):
            price = max(0, 1 - w * Fraction(m - 1, m))
            prices = {i: price if i in side else 0 for i in taxa}
            bound = crossing_certificate(taxa, weights, {side: w}, 0, prices, {})
            assert bound == min(2 * m + w, m + m * w)
            assert bound == min(a + w * b for a, b in scores)
            if m == 512 and w == 2:
                assert bound == 1026
                print(f"Block certificate on {2*m} leaves at weight {w} attains {bound}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for verification.")
    check_change_model()
    check_topology_constraints()
    check_binary_and_ternary_examples()
    check_fractional_star()
    check_mixed_examples()
    check_block_optimum()
    print("Tree, parity, dual, recoding and panel checks passed.")
