#!/usr/bin/env python3
"""Exact independent checks and an optional local-probability calculator.

Only Python's standard library is used.  The graph minimum in the first check
enumerates internal assignments; it does not reuse the Fitch recurrence.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import json
from repair import optimize


PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def quartet(i, q):
    a, b = PAIRINGS[q]
    return ((4 * i + a[0], 4 * i + a[1]),
            (4 * i + b[0], 4 * i + b[1]))


def graft(backbone, choice):
    if isinstance(backbone, int):
        return quartet(backbone, choice[backbone])
    return tuple(graft(x, choice) for x in backbone)


def fitch(tree, pattern):
    if isinstance(tree, int):
        return frozenset((pattern[tree],)), 0
    a, x = fitch(tree[0], pattern)
    b, y = fitch(tree[1], pattern)
    c = a & b
    return (c, x + y) if c else (a | b, x + y + 1)


def graph(tree):
    edges, labels = [], {}

    def visit(t):
        v = len(labels)
        labels[v] = t if isinstance(t, int) else None
        if not isinstance(t, int):
            for child in t:
                w = visit(child)
                edges.append((v, w))
        return v
    visit(tree)
    return labels, edges


def assignment_minimum(tree, pattern):
    labels, edges = graph(tree)
    inner = [v for v, label in labels.items() if label is None]
    fixed = {v: pattern[label] for v, label in labels.items() if label is not None}
    best = len(edges)
    for states in product((0, 1), repeat=len(inner)):
        values = fixed | dict(zip(inner, states))
        best = min(best, sum(values[a] != values[b] for a, b in edges))
    return best


def support(pattern):
    for q, ((a, b), (c, d)) in enumerate(PAIRINGS):
        if pattern[a] == pattern[b] and pattern[c] == pattern[d] and pattern[a] != pattern[c]:
            return q
    return None


def split_characters(tree):
    labels, edges = graph(tree)
    n = sum(label is not None for label in labels.values())
    adj = defaultdict(set)
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    chars = set()
    for a, b in edges:
        seen, stack = {a}, [a]
        while stack:
            v = stack.pop()
            for w in adj[v]:
                if {v, w} == {a, b} or w in seen:
                    continue
                seen.add(w)
                stack.append(w)
        side = {labels[v] for v in seen if labels[v] is not None}
        if len(side) < 2 or len(side) > n - 2:
            continue
        if 0 in side:
            side = set(range(n)) - side
        chars.add(tuple(int(i in side) for i in range(n)))
    return sorted(chars)


def local_probability(columns, offset):
    """Exact multinomial count via a two-dimensional coefficient recurrence."""
    weights = {(0, 0): 1}
    for _ in range(columns):
        nxt = defaultdict(int)
        for (a, b), w in weights.items():
            nxt[a, b] += 5 * w
            nxt[a - 1, b - 1] += w
            nxt[a + 1, b] += w
            nxt[a, b + 1] += w
        weights = nxt
    return Fraction(sum(w for (a, b), w in weights.items()
                        if a <= offset and b <= offset), 8 ** columns)


def main():
    parser = ArgumentParser()
    parser.add_argument('--columns', type=int)
    parser.add_argument('--offset', type=int, default=2)
    args = parser.parse_args()
    if args.columns is not None:
        if args.columns < 0 or args.offset < 0:
            parser.error('columns and offset must be nonnegative')
        p = local_probability(args.columns, args.offset)
        print(json.dumps({'columns': args.columns, 'offset': args.offset,
                          'numerator': p.numerator, 'denominator': p.denominator,
                          'decimal': float(p)}, indent=2))
        return

    patterns = list(product((0, 1), repeat=4))
    graph_checks = 0
    for pattern in patterns:
        messages = [fitch(quartet(0, q), pattern) for q in range(3)]
        assert len({m[0] for m in messages}) == 1
        for q in range(3):
            assert messages[q][1] == assignment_minimum(quartet(0, q), pattern)
            assert messages[q][1] + (support(pattern) == q) == \
                messages[0][1] + (support(pattern) == 0)
            graph_checks += 1

    safe = 0
    bad = Counter()
    for block in product(patterns, repeat=3):
        votes = Counter(support(c) for c in block)
        good = all(votes[q] <= votes[0] + 2 for q in range(3))
        predicted_bad = [q for q in (1, 2) if all(support(c) == q for c in block)]
        assert good == (not predicted_bad)
        if good:
            safe += 1
        else:
            bad[predicted_bad[0]] += 1
        repair = predicted_bad[0] if predicted_bad else 0
        observed_repair = (0 if votes[1] <= votes[0] + 2 and votes[2] <= votes[0] + 2
                           else (1 if votes[2] <= votes[1] else 2))
        assert repair == observed_repair
        gain = (2 if repair == 0 else 0) + votes[repair] - 2 - votes[0]
        assert gain == int(not good)
    assert safe == 4080 and bad == {1: 8, 2: 8}
    assert Fraction(safe, 16**3) == Fraction(255, 256)

    # Every grafted character on two gadgets, every local-choice configuration.
    graft_checks = 0
    backbone = (0, 1)
    truth = graft(backbone, (0, 0))
    signal = split_characters(truth)
    assert len(signal) == 5  # n - 3, including the macro backbone edge.
    for i in range(2):
        assert Counter(support(c[4*i:4*i+4]) for c in signal)[0] == 2
        assert all(support(c[4*i:4*i+4]) not in (1, 2) for c in signal)
    for pattern in product((0, 1), repeat=8):
        baseline = fitch(truth, pattern)[1]
        observed = optimize([''.join(map(str, pattern))])
        observed_tree = graft(backbone, observed['chosen_pairings'])
        observed_score = fitch(observed_tree, pattern)[1]
        for choice in product(range(3), repeat=2):
            target = graft(backbone, choice)
            predicted = baseline + sum((support(pattern[4*i:4*i+4]) == 0) -
                                       (support(pattern[4*i:4*i+4]) == choice[i])
                                       for i in range(2))
            assert fitch(target, pattern)[1] == predicted
            assert observed_score <= fitch(target, pattern)[1]
            assert baseline - observed_score == observed['score_improvement']
            graft_checks += 1

    # Several arbitrary backbones: explicit full internal-split coverage.
    backbones = [(0, 1), ((0, 1), 2), ((0, 1), (2, 3)), (0, (1, (2, 3)))]
    for backbone in backbones:
        def tip_list(t):
            return [t] if isinstance(t, int) else tip_list(t[0]) + tip_list(t[1])
        r = len(tip_list(backbone))
        tree = graft(backbone, [0] * r)
        chars = split_characters(tree)
        assert len(chars) == 4*r - 3
        for i in range(r):
            v = Counter(support(c[4*i:4*i+4]) for c in chars)
            assert v[0] == 2 and v[1] == v[2] == 0
        assert all(fitch(tree, c)[1] == 1 for c in chars)

    assert local_probability(3, 2) == Fraction(255, 256)
    assert local_probability(24, 2) == Fraction(1754283764359555967619,
                                               2361183241434822606848)
    print(json.dumps({'status': 'passed', 'graph_minimum_checks': graph_checks,
                      'noise_blocks': 4096, 'safe_blocks': safe,
                      'bad_blocks_by_alternative': dict(bad),
                      'graft_score_checks': graft_checks,
                      'full_split_backbones': len(backbones),
                      'local_survival': '255/256'}, indent=2))


if __name__ == '__main__':
    main()
