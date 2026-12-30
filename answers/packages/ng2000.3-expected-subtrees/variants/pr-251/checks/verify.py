#!/usr/bin/env python3
"""Check the reductions by literal tree restriction and exact rational arithmetic."""
from functools import lru_cache
from itertools import combinations, permutations
from fractions import Fraction
import json
from pathlib import Path


def canon(t):
    if isinstance(t, int):
        return t
    a, b = map(canon, t)
    return tuple(sorted((a, b), key=repr))


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    first, rest = labels[0], labels[1:]
    result = []
    for size in range(len(rest)):
        for subset in combinations(rest, size):
            left = (first,) + subset
            right = tuple(x for x in rest if x not in subset)
            result += [canon((a, b)) for a in trees(left) for b in trees(right)]
    assert len(result) == len(set(result))
    return tuple(result)


def restrict(t, keep):
    if isinstance(t, int):
        return t if t in keep else None
    a, b = restrict(t[0], keep), restrict(t[1], keep)
    if a is None:
        return b
    if b is None:
        return a
    return canon((a, b))


def displays(t, q):
    out, a, b = q
    assert len(set(q)) == 3
    return restrict(t, frozenset(q)) == canon((out, (a, b)))


def addresses(t, prefix=(), out=None):
    if out is None:
        out = {}
    if isinstance(t, int):
        out[t] = prefix
    else:
        addresses(t[0], prefix + (0,), out)
        addresses(t[1], prefix + (1,), out)
    return out


def lcp(a, b):
    result = 0
    for x, y in zip(a, b):
        if x != y:
            break
        result += 1
    return result


def caterpillar(order, anchor):
    result = anchor
    for x in reversed(order):
        result = canon((x, result))
    return result


def local_queries(t, anchor):
    i, j, k = t
    return [(a, b, anchor) for a, b in permutations(t, 2)] + [(i, j, k), (k, i, j)]


def reduction(n, instance):
    """Return the exact uniform-half instance on n+1 taxa in O(m) output records."""
    raw = [q for t in instance for q in local_queries(t, n)]
    assert len(raw) == 8 * len(instance)
    return {q: Fraction(1, 2) for q in raw}


def between(position, t):
    i, j, k = t
    return position[i] < position[j] < position[k] or position[k] < position[j] < position[i]


def tight_examples():
    queries = [(0, 1, 3), (1, 0, 3), (1, 2, 3), (0, 1, 2), (2, 0, 1), (2, 1, 3)]
    patterns = {}
    for tree in trees(tuple(range(4))):
        a = addresses(tree)
        depths = tuple(lcp(a[x], a[3]) for x in range(3))
        patterns[depths] = tree
    for size, scale, sample in [
        (5, 9, [(0, 0, 1), (0, 1, 2), (1, 0, 0), (1, 0, 0),
                (1, 0, 1), (1, 2, 0), (1, 2, 0)]),
        (6, 8, [(0, 0, 1), (0, 2, 1), (1, 0, 0), (1, 0, 1), (1, 2, 0)])
    ]:
        # Ranks record the order of divergence down the anchor path.
        atoms = [patterns[p] for p in sample]
        prob = [Fraction(sum(displays(t, q) for t in atoms), len(atoms)) for q in queries[:size]]
        eps = Fraction(1, 2) - min(prob)
        failed = sum(not between([(r[x], sign*x) for x in range(3)], (0, 1, 2))
                     for r in sample for sign in (-1, 1))
        assert Fraction(failed, 2*len(atoms)) == scale*eps
        assert eps == Fraction(1, 2*len(atoms))


def verify():
    tight_examples()
    report = {"tree_counts": {}, "triple_restrictions": 0, "local_support_checks": 0}
    for size in range(3, 7):
        ts = trees(tuple(range(size)))
        report["tree_counts"][size] = len(ts)
        anchor = size - 1
        for tree in ts:
            word = addresses(tree)
            rank = {x: lcp(word[x], word[anchor]) for x in range(anchor)}
            for q in permutations(range(size), 3):
                i, j, k = q
                encoded = (lcp(word[i], word[j]) < lcp(word[j], word[k]) and
                           lcp(word[i], word[k]) < lcp(word[j], word[k]))
                assert displays(tree, q) == encoded
                report["triple_restrictions"] += 1
            for a, b in permutations(range(anchor), 2):
                assert displays(tree, (a, b, anchor)) == (rank[a] < rank[b])
            for t in permutations(range(anchor), 3):
                i, j, k = t
                queries = [(i, j, anchor), (j, i, anchor), (j, k, anchor), (i, j, k), (k, i, j)]
                weighted = sum(w * displays(tree, q) for q, w in zip(queries, [2, 3, 2, 2, 3]))
                assert weighted + int(not between(rank, t)) <= 6
                a, b, c, e, f = [int(displays(tree, q)) for q in queries]
                d = int(displays(tree, (k, j, anchor)))
                errors = sum(not between({v: (rank[v], sign*v) for v in rank}, t)
                             for sign in (-1, 1))
                assert errors + 2*a + 4*b + 3*c + 4*e + 5*f <= 9
                assert errors + a + 3*b + 3*c + d + 4*e + 4*f <= 8
                if len({rank[i], rank[j], rank[k]}) != 3:
                    continue
                first = int(displays(tree, (i, j, k)))
                last = int(displays(tree, (k, i, j)))
                score = int(rank[i] < rank[j]) + int(rank[k] < rank[j])
                assert first + last <= 1
                if first + last == 1:
                    assert score >= 1
                    assert (score == 1) == between(rank, t)
                perturbed = {a: (anchor + 1) * rank[a] + a for a in rank}
                assert len(set(perturbed.values())) == len(perturbed)
                if between(rank, t):
                    assert between(perturbed, t)
                report["local_support_checks"] += 1

    # Every betweenness-constraint family on four labels, with endpoint reversal identified.
    n = 4
    constraints = [(i, j, k) for i, j, k in permutations(range(n), 3) if i < k]
    assert len(constraints) == 12
    orders = list(permutations(range(n)))
    order_masks = []
    for order in orders:
        p = {x: order.index(x) for x in order}
        order_masks.append(sum(1 << b for b, t in enumerate(constraints) if between(p, t)))
    tree_masks = []
    for tree in trees(tuple(range(n + 1))):
        word = addresses(tree)
        p = {x: lcp(word[x], word[n]) for x in range(n)}
        tree_masks.append(sum(1 << b for b, t in enumerate(constraints) if between(p, t)))
    yes = 0
    exact_pairs = 0
    for mask in range(1 << len(constraints)):
        good_orders = [order for order, covered in zip(orders, order_masks) if mask & covered == mask]
        assert bool(good_orders) == any(mask & covered == mask for covered in tree_masks)
        instance = [t for b, t in enumerate(constraints) if mask >> b & 1]
        requested = reduction(n, instance)
        if good_orders:
            yes += 1
        for order in good_orders:
            tree = caterpillar(order, n)
            reverse = caterpillar(order[::-1], n)
            for q, target in requested.items():
                actual = Fraction(int(displays(tree, q)) + int(displays(reverse, q)), 2)
                assert actual == target
            exact_pairs += 1
    report.update({"constraint_families": 4096, "satisfiable_families": yes,
                   "exact_two_tree_witnesses": exact_pairs, "arithmetic": "exact integers and fractions",
                   "verification_boundary": "finite witness checks and local inequalities including tied depths"})
    print(json.dumps(report, indent=2))
    assert json.loads(Path(__file__).with_name("results.json").read_text()) == json.loads(json.dumps(report))


if __name__ == "__main__":
    verify()
