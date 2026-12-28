"""Check reconstruction against explicit switches, without path-pattern compilation."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import sqrt

from canonical import (classes, compile_set, decision, fit, global_fit,
                       recover, samples, subsets, sums_grid, tree)


def displays(k, n, edges):
    if not edges:
        assert k == 0 and n == 1
        return {(F(0),)}
    incoming = defaultdict(list)
    children = defaultdict(set)
    for a, b, w in edges:
        assert 0 <= a <= k and a < b <= k + n and w > 0
        incoming[b].append((a, w))
        children[a].add(b)
    for i in range(1, k + 1):
        assert len(children[i]) >= 2
    result = set()
    for switch in product(*(incoming[i] for i in range(1, n + k + 1))):
        distances = [0]
        ancestors = [{0}]
        for v, (p, w) in enumerate(switch, start=1):
            distances.append(distances[p] + w)
            ancestors.append(ancestors[p] | {v})
        out = distances[k+1:]
        for a, b in combinations(range(k+1, n+k+1), 2):
            out.append(max(distances[i] for i in ancestors[a] & ancestors[b]))
        result.add(tuple(out))
    return result


def verify(data):
    plan = compile_set(data)
    assert plan is not None
    graph = plan.network()
    assert displays(plan.internal, plan.taxa, graph) == set(plan.signature)
    return graph


def small():
    # Compare every length assignment on rooted stars and one internal vertex.
    possible = set()
    for k in (0, 1):
        opts = [(a, b, w) for a in range(k+1) for b in range(a+1, k+3) for w in (1, 2)]
        for edges in subsets(opts):
            pairs = {(a, b) for a, b, _ in edges}
            if not all(any(v == j for u, v in pairs) for j in range(1, k+3)):
                continue
            if k and not {(1, 2), (1, 3)} <= pairs:
                continue
            s = displays(k, 2, edges)
            key = tuple(sorted(s))
            possible.add(key)
            plan = compile_set(s)
            assert plan and plan.internal <= k
            assert displays(plan.internal, 2, plan.network()) == s
            assert verify(reversed(key)) == plan.network()
    assert possible
    # The only feasible signatures with zero shared depths are Cartesian products.
    all_stars = tuple((x, y, 0) for x, y in product(range(1, 3), repeat=2))
    observed = {plan.signature for plan in classes(all_stars)}
    rectangles = {tuple((x, y, 0) for x, y in product(a, b))
                  for a in subsets((1, 2)) for b in subsets((1, 2)) if a and b}
    assert observed == rectangles


def comparisons():
    # Feasibility and the lexicographic witness via exhaustive Boolean assignments.
    atoms = tuple(range(4))
    bit = {j: 1 << j for j in atoms}
    patterns = list(subsets(atoms))[1:]
    for i, j in product(range(len(patterns)), repeat=2):
        good = [(patterns[i], patterns[j]), (patterns[14-i],)]
        bad = (1 + j, (1 + i) ^ 15)
        choices = []
        for assignment in product((0, 1), repeat=len(atoms)):
            mask = sum(bit[k] for k in atoms if assignment[k])
            if any(mask & m == m for m in bad):
                continue
            if all(any(all(assignment[k] for k in p) for p in family) for family in good):
                choices.append(mask)
        saved = decision(good, bad, bit)
        assert (saved is not None) == bool(choices)
        if choices:
            assert recover(saved) == choices[0]


def fitting():
    y = [(1, 2, 0), (2, 1, 0)]
    assert compile_set(y) is None and len(global_fit(y).signature) == 1
    assert fit(y).signature == ((F(1), F(2), F(0)),)
    missing = [(x, y, 0) for x, y in product(range(1, 4), repeat=2) if (x, y) != (3, 3)]
    assert len(fit(missing).signature) == 6
    complete = fit(missing, [(3, 3, 0)])
    assert len(complete.signature) == 9
    assert global_fit(missing).signature == complete.signature
    assert displays(0, 2, complete.network()) == set(complete.signature)
    assert compile_set([(0,), (1,)]) is None
    assert verify([(0,)]) == ()
    verify([("3/5",), ("7/2",)])
    verify([(2, 3, 5, 1, 0, 0)])
    verify([(2, 3, 5, 1, 1, 1)])
    verify([("3/2", "9/5", "1/3")])
    for example in [(), (1, 2), (-1,), (1, 2, 1), (3, 3, 3, 2, 1, 2)]:
        try:
            tree(example)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid code accepted")
    mixed = [(3,3,2), (4,4,3), (5,5,4), (3,4,1), (4,3,1), (4,5,2), (5,4,2)]
    assert verify(mixed) == ((0,1,1), (0,1,2), (1,2,2), (1,3,1),
                              (2,4,1), (2,5,1), (3,4,1), (3,5,1))


def rational():
    assert sums_grid(1, {F(1), F(2)}, F(3)) == {F(i, 2) for i in range(7)}
    rows = [(0,1,0), (0,0,1), (-1,1,1), (0,1,-1), (-1,2,0)]
    planes = {tuple(map(F, s)) for s in rows}

    def signs(point):
        def test(c, a, b):
            v = c + a * point[0] + b * point[1]
            return (v > 0) - (v < 0)
        return tuple(test(*p) for p in rows)
    hit = {signs(p) for p in samples(planes, 2, F(1))}
    assert signs((sqrt(2)/4, sqrt(3)/3)) in hit
    assert all(signs(p) in hit for p in product([F(i,20) for i in range(21)], repeat=2))


if __name__ == "__main__":
    comparisons()
    small()
    fitting()
    rational()
    print("Canonical selection, display sets, fitting and rational samples agree.")
