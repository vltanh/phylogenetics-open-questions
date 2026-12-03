"""Exact finite quartet parsimony and equal-input models on one-transfer networks."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod

ZERO = Fraction(0)
ONE = Fraction(1)
TIPS = "ABCD"
BASE, TRUE, FALSE = "AB", "AC", "AD"


def add_transfer(donor, recipient, short=Fraction(99, 100),
                 long_a=Fraction(1, 10), long_d=Fraction(1, 10), transfer=ONE):
    """Subdivide contemporaneous pendant edges in ((A,B),(C,D))."""
    edges = [("r", "u", short), ("r", "v", short)]
    for tip in TIPS:
        parent = "u" if tip in "AB" else "v"
        fidelity = {"A": long_a, "D": long_d}.get(tip, short)
        if tip == donor:
            edges.extend(((parent, "d", short), ("d", tip, fidelity)))
        elif tip == recipient:
            edges.extend(((parent, "h", short), ("h", tip, fidelity)))
        else:
            edges.append((parent, tip, fidelity))
    edges.append(("d", "h", transfer))
    return edges


def switch(network, horizontal):
    kept = []
    for parent, child, fidelity in network:
        if child == "h" and (parent == "d") != horizontal:
            continue
        kept.append((parent, child, fidelity))
    return kept


def child_index(edges):
    children = defaultdict(list)
    for a, b, s in edges:
        children[a].append((b, s))
    return children


def canonical_pair(a, b):
    chosen = {a, b}
    return "".join(sorted(chosen if "A" in chosen else set(TIPS) - chosen))


def displayed_split(tree):
    children = child_index(tree)
    result = set()

    def visit(v):
        if v in TIPS:
            return {v}
        tips = set().union(*(visit(u) for u, _ in children[v]))
        if len(tips) == 2:
            result.add(canonical_pair(*tips))
        return tips

    assert visit("r") == set(TIPS)
    assert len(result) == 1
    return result.pop()


def pattern_class(pattern):
    values = set(pattern)
    if len(values) != 2:
        return None
    a = pattern[0]
    peers = [tip for tip, x in zip(TIPS, pattern) if x == a]
    return "".join(peers) if len(peers) == 2 else None


def parsimony(tree, pattern, states):
    """Sankoff over rooted trees, retaining degree-two subdivision nodes."""
    children = child_index(tree)
    observed = dict(zip(TIPS, pattern))

    def subtree(v):
        if v in observed:
            return [0 if x == observed[v] else 5 for x in range(states)]
        tables = [subtree(u) for u, _ in children[v]]
        return [sum(min(row[y] + int(x != y) for y in range(states)) for row in tables)
                for x in range(states)]

    return min(subtree("r"))


def class_parsimony(displays, pattern):
    klass = pattern_class(pattern)
    if klass is None:
        return len(set(pattern)) - 1
    return 1 if klass in displays else 2


def equal_input(tree, states):
    """Uniform stationary equal-input distribution by pruning."""
    children = child_index(tree)
    law = {}
    for pattern in product(range(states), repeat=4):
        observed = dict(zip(TIPS, pattern))

        def subtree(v):
            if v in observed:
                return [ONE if x == observed[v] else ZERO for x in range(states)]
            tables = [(subtree(u), fidelity) for u, fidelity in children[v]]
            return [prod(fidelity * row[x] + (1 - fidelity) * sum(row) / states
                         for row, fidelity in tables) for x in range(states)]

        law[pattern] = sum(subtree("r")) / states
    assert sum(law.values()) == ONE
    return law


def cfn_flips(tree):
    """Independent check via explicit Bernoulli edge flips and stationary root."""
    children = child_index(tree)
    lookup = {(u, v): index for index, (u, v, _) in enumerate(tree)}
    probs = [(ONE - fidelity) / 2 for _, _, fidelity in tree]
    outcomes = Counter()
    for flips in product((0, 1), repeat=len(tree)):
        weight = prod(p if bit else 1 - p for p, bit in zip(probs, flips)) / 2
        observed = {}

        def propagate(v, x):
            if v in TIPS:
                observed[v] = x
            for u, _ in children[v]:
                propagate(u, x ^ flips[lookup[v, u]])

        propagate("r", 0)
        pattern = tuple(observed[v] for v in TIPS)
        outcomes[pattern] += weight
        outcomes[tuple(1 - x for x in pattern)] += weight
    return dict(outcomes)


def path_fidelity(tree, start, finish):
    adjacent = defaultdict(list)
    for u, v, f in tree:
        adjacent[u].append((v, f))
        adjacent[v].append((u, f))

    def walk(u, previous):
        if u == finish:
            return ONE
        for v, f in adjacent[u]:
            if v != previous and (suffix := walk(v, u)) is not None:
                return f * suffix
        return None

    return walk(start, None)


def class_mass(law):
    counts = Counter()
    for pattern, weight in law.items():
        counts[pattern_class(pattern)] += weight
    return counts


def mix(left, right, horizontal):
    return {pattern: (1 - horizontal) * p + horizontal * right[pattern]
            for pattern, p in left.items()}


def linked_gap(probs, length):
    """Expectation of max(N0,N2)-max(N0,N1) by the exact count law."""
    table = {(0, 0, 0): ONE}
    for _ in range(length):
        next_layer = Counter()
        for counts, weight in table.items():
            next_layer[counts] += weight * probs[None]
            for i, split in enumerate((BASE, TRUE, FALSE)):
                state = tuple(n + (j == i) for j, n in enumerate(counts))
                next_layer[state] += weight * probs[split]
        table = next_layer
    return sum(weight * (max(n0, n2) - max(n0, n1))
               for (n0, n1, n2), weight in table.items())
