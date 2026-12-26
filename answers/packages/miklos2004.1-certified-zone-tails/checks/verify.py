"""Compare a single-character graph with direct skeleton enumeration on toy tables."""

from collections import defaultdict
from fractions import Fraction as F
from graphlib import TopologicalSorter
from itertools import combinations, product
from math import prod


def graph(cap, tables, envelope=None):
    """Arcs are destination, first symbols, second symbols, scalar weight."""
    edges = defaultdict(list)
    for kind in tables:
        start, finish = kind
        has_match = finish == "M"

        def module(family, index=0):
            return kind, family, index

        def arc(source, target, first=0, second=0, weight=1):
            edges[source].append((target, first, second, weight))

        def exit_zone(source):
            arc(source, finish, int(has_match), int(has_match))

        arc(start, module("d"))
        for i in range(cap):
            arc(module("d", i), module("d", i + 1), first=1)
            arc(module("i", i + 1), module("i", i), second=1)
        for a, b in product(range(cap + 1), repeat=2):
            arc(module("d", a), module("i", b), weight=tables[kind].get((a, b), 0))
        exit_zone(module("i"))

        if envelope is None:
            continue

        scale, r, s = envelope[kind]
        arc(start, module("long_a"), weight=scale)
        arc(start, module("short_a"), weight=scale)
        for i in range(cap + 1):
            arc(module("long_a", i), module("long_a", i + 1), first=1, weight=r)
            arc(module("short_a", i), module("long_b"))
            arc(module("long_b", i), module("long_b", i + 1), second=1, weight=s)
        for i in range(cap):
            arc(module("short_a", i), module("short_a", i + 1), first=1, weight=r)
        arc(module("long_a", cap + 1), module("long_a", cap + 1), first=1, weight=r)
        arc(module("long_a", cap + 1), module("b_loop"))
        arc(module("b_loop"), module("b_loop"), second=1, weight=s)
        arc(module("long_b", cap + 1), module("long_b", cap + 1), second=1, weight=s)
        exit_zone(module("b_loop"))
        exit_zone(module("long_b", cap + 1))

    silent = TopologicalSorter()
    for source, choices in edges.items():
        silent.add(source)
        for dest, a, b, _ in choices:
            silent.add(dest)
            if a == b == 0:
                silent.add(dest, source)
    return edges, tuple(silent.static_order())


def match_factor(x, y):
    return F(2, 3) if x == y else F(1, 5)


def forward(x, y, compiled):
    edges, order = compiled
    dp = defaultdict(F)
    dp[0, 0, "I"] = F(1)
    for i, j, state in product(range(len(x) + 1), range(len(y) + 1), order):
        previous = dp[i, j, state]
        if not previous:
            continue
        for target, a, b, factor in edges.get(state, ()):
            if i + a > len(x) or j + b > len(y):
                continue
            if a and b:
                factor *= match_factor(x[i], y[j])
            elif a:
                factor *= x[i]
            elif b:
                factor *= y[j]
            dp[i + a, j + b, target] += previous * factor
    return dp[len(x), len(y), "E"]


def skeletons(x, y):
    """Each increasing match list is a choice of equal-sized index sets."""
    for k in range(min(len(x), len(y)) + 1):
        for first, second in product(combinations(range(len(x)), k),
                                     combinations(range(len(y)), k)):
            spans = []
            for cuts, length in ((first, len(x)), (second, len(y))):
                padded = (-1, *cuts, length)
                spans.append(tuple(b - a - 1 for a, b in zip(padded, padded[1:])))
            kinds = ("IE",) if k == 0 else ("IM",) + ("MM",) * (k - 1) + ("ME",)
            common = prod(match_factor(x[i], y[j]) for i, j in zip(first, second))
            common *= prod(x[i] for i in range(len(x)) if i not in first)
            common *= prod(y[j] for j in range(len(y)) if j not in second)
            yield tuple(zip(kinds, *spans)), common


def contributions(x, y, tables, envelope, cap):
    for zones, common in skeletons(x, y):
        passed = all(max(a, b) <= cap for _, a, b in zones)
        exact = common * prod(tables[t].get((a, b), 0) for t, a, b in zones)
        augmented = common
        for t, a, b in zones:
            scale, r, s = envelope[t]
            augmented *= (tables[t].get((a, b), 0) if max(a, b) <= cap else
                          scale * r ** a * s ** b)
        yield exact, exact if passed else 0, augmented


def check():
    kinds = ("IM", "MM", "ME", "IE")
    trials = positive = 0
    for seed in range(5):
        envelope = {
            t: (F(k + 2, 12), F(2 + seed % 3, 5), F(6 - k, 6))
            for k, t in enumerate(kinds)
        }
        tables = {}
        for k, t in enumerate(kinds):
            scale, r, s = envelope[t]
            tables[t] = {(a, b): scale * r ** a * s ** b *
                         F((a * 7 + b * 3 + a * b * 5 + seed * 19 + k) % 13, 12)
                         for a, b in product(range(5), repeat=2)}
        for cap in range(5):
            low_machine = graph(cap, tables)
            up_machine = graph(cap, tables, envelope)
            assert sum(map(len, up_machine[0].values())) <= 100 * (cap + 1) ** 2
            for m, n in product(range(5), repeat=2):
                x = tuple(F(1 + (i + seed) % 3, 4) for i in range(m))
                y = tuple(F(1 + (i * 2 + seed) % 3, 4) for i in range(n))
                weights = list(contributions(x, y, tables, envelope, cap))
                exact, low, up = map(sum, zip(*weights))
                assert forward(x, y, low_machine) == low <= exact <= up
                assert forward(x, y, up_machine) == up
                if cap >= max(m, n):
                    assert low == exact == up
                if low > 0:
                    tv = sum(abs(e / exact - l / low) for e, l, _ in weights) / 2
                    assert tv == 1 - low / exact <= 1 - low / up
                    positive += 1
                trials += 1
    print(f"Checked {trials} compiled likelihood pairs and {positive} posterior certificates.")


if __name__ == "__main__":
    check()
