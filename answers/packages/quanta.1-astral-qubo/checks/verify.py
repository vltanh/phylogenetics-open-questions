"""Exact quartet score, feasible vectors, QUBO minima and repair checks."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from astral_qubo import Grammar, energy


def mask(nested):
    return nested if isinstance(nested, int) else mask(nested[0]) | mask(nested[1])


@lru_cache
def binary_trees(bits):
    if bits.bit_count() == 1:
        return (bits,)
    result = []
    a = (bits - 1) & bits
    while a:
        b = bits ^ a
        if a < b:
            for left, right in product(binary_trees(a), binary_trees(b)):
                result.append((left, right))
        a = (a - 1) & bits
    return tuple(result)


def clades(tree):
    if isinstance(tree, int):
        return {tree}
    return {mask(tree)} | clades(tree[0]) | clades(tree[1])


def tree_rules(tree):
    if isinstance(tree, int):
        return set()
    a, b = sorted(map(mask, tree))
    return {(a | b, a, b)} | tree_rules(tree[0]) | tree_rules(tree[1])


def dist_for(tree):
    labels, adj = {}, []
    def append(node, parent=None):
        i = len(adj)
        adj.append([])
        if parent is not None:
            adj[i].append(parent)
            adj[parent].append(i)
        if isinstance(node, int):
            labels[i] = node
        else:
            for c in node:
                append(c, i)
        return i
    append(tree)
    dist = {}
    for v, x in labels.items():
        stack = [(v, -1, 0)]
        while stack:
            w, prev, d = stack.pop()
            if w in labels:
                dist[x, labels[w]] = d
            stack.extend((u, w, d+1) for u in adj[w] if u != prev)
    return dist, sorted(labels.values())


def resolved(tree):
    dist, labels = dist_for(tree)
    rights = []
    for a, b, c, d in combinations(labels, 4):
        lefts = [(a, b, c, d), (a, c, b, d), (a, d, b, c)]
        values = [dist[u, v] + dist[w, z] for u, v, w, z in lefts]
        low = min(values)
        if values.count(low) == 1:
            u, v, w, z = lefts[values.index(low)]
            rights.append(tuple(sorted((u | v, w | z))))
    return rights


def support(outgroup, tree, records):
    established = set(resolved((outgroup, tree)))
    return sum(w for quart, w in records if quart in established)


def choose_data(universe, rng):
    taxa = [1 << i for i in range(universe.bit_length()) if 1 << i & universe]
    records = Counter()
    for _ in range(7):
        labels = rng.sample(taxa, rng.randint(3, len(taxa)))
        while len(labels) > 1:
            indexes = rng.sample(range(len(labels)), rng.randint(2, min(4, len(labels))))
            subtree = tuple(labels[j] for j in indexes)
            labels = [x for j, x in enumerate(labels) if j not in indexes] + [subtree]
        factor = Fraction(rng.randint(1, 10), rng.randint(1, 7))
        for quart in resolved(labels[0]):
            records[quart] += factor
    return sorted(records.items())


def fractional_witness(grammar, feasible):
    """Verify the exact product-conditional decomposition of a rational mixture."""
    patterns = sorted(feasible)
    if len(patterns) < 2:
        return
    weights = [Fraction(i+1, len(patterns)*(len(patterns)+1)//2) for i in range(len(patterns))]
    fractional = [sum(weight * bits[i] for weight, bits in zip(weights, patterns))
                  for i in range(len(grammar.rules))]
    outgoing = {
        c: sum(fractional[i] for i in grammar.by_parent.get(c, ()))
        for c in grammar.order if c.bit_count() > 1
    }
    recovered = [0] * len(grammar.rules)
    total = 0
    for bits in patterns:
        probability = Fraction(1)
        for i, bit in enumerate(bits):
            if bit:
                rate = outgoing[grammar.rules[i].parent]
                if rate == 0:
                    probability = 0
                    break
                probability *= fractional[i] / rate
        for i, bit in enumerate(bits):
            recovered[i] += probability * bit
        total += probability
    assert total == 1 and recovered == fractional


def check_case(universe, out, allowed, records, rng, stats):
    grammar = Grammar(universe, out, allowed, records)
    rule_index = {
        (rule.parent, min(rule.left, rule.right), max(rule.left, rule.right)): i
        for i, rule in enumerate(grammar.rules)
    }
    eligible = {
        c for c in clades(out)
    }
    eligible |= {universe ^ out}
    eligible |= {1 << i for i in range(universe.bit_length()) if 1 << i & universe}
    eligible |= {universe ^ c if c & out else c for c in allowed}
    feasible = {}
    trees = binary_trees(universe ^ out)
    for nested in trees:
        if not clades(nested) <= eligible:
            continue
        ids = {rule_index[r] for r in tree_rules(nested)}
        bits = tuple(int(i in ids) for i in range(len(grammar.rules)))
        assert len(ids) == universe.bit_count() - 2 and grammar.tree(bits) is not None
        actual = 2 * support(out, nested, records)
        assert grammar.score(bits) == actual
        feasible[bits] = actual
        stats["quartet_scores"] += 1

    answer = grammar.best()
    assert (answer is None) == (not feasible)
    if not feasible:
        stats["infeasible_spaces"] += 1
        return
    assert grammar.score(answer) == max(feasible.values())
    incumbent = min(feasible, key=feasible.__getitem__)
    coefficients, offset, penalty = grammar.qubo(incumbent, epsilon=Fraction(1, 11))
    assert penalty == grammar.upper[grammar.root] - feasible[incumbent] + Fraction(1, 11)
    exhaustive = len(grammar.rules) <= 12
    pool = (list(product((0, 1), repeat=len(grammar.rules))) if exhaustive else
            [tuple(rng.randrange(2) for _ in grammar.rules) for _ in range(140)])
    best = None
    for bits in pool:
        assert (grammar.tree(bits) is not None) == (bits in feasible)
        expected = grammar.upper[grammar.root] - grammar.score(bits)
        for c, violation in grammar.flow(bits).items():
            expected += grammar.upper[c] * violation + penalty * violation**2
        assert expected == energy(coefficients, offset, bits)
        if bits in feasible:
            assert expected == grammar.upper[grammar.root] - feasible[bits]
        else:
            assert expected >= penalty
        best = expected if best is None else min(best, expected)
        stats["qubo_assignments"] += 1
    if exhaustive:
        assert best == grammar.upper[grammar.root] - max(feasible.values())
        stats["exhaustive_qubo_minima"] += 1
    for sample in rng.sample(pool, min(18, len(pool))):
        got = grammar.best(sample)
        def key(vector):
            return sum(a != b for a, b in zip(sample, vector)), -feasible[vector]
        assert key(got) == min(map(key, feasible))
        stats["nearest_repairs"] += 1
    fractional_witness(grammar, feasible)
    if len(feasible) >= 2:
        stats["fractional_flows"] += 1


def main():
    rng = random.Random(20261204)
    stats = Counter()
    for n in range(3, 8):
        universe = (1 << n) - 1
        out = 1 << rng.randrange(n)
        records = choose_data(universe, rng)
        check_case(universe, out, set(), records, rng, stats)
        check_case(universe, out, set(range(1, universe)), records, rng, stats)
        full = Grammar(universe, out, set(range(1, universe)), records)
        m = n - 1
        assert len(full.rules) == (3**m - 2 * 2**m + 1) // 2
        stats["full_space_rule_counts"] += 1
        for _ in range(14):
            out = 1 << rng.randrange(n)
            records = choose_data(universe, rng)
            trees = binary_trees(universe ^ out)
            picked = rng.sample(trees, min(len(trees), rng.randint(1, 5)))
            raw = set().union(*map(clades, picked))
            allowed = {c if rng.randrange(2) else universe ^ c for c in raw}
            check_case(universe, out, allowed, records, rng, stats)
    print(json.dumps(stats, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
