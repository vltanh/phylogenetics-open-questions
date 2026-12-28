"""Exact replay of the nested A2 call, including face merges and split cuts."""
from collections import defaultdict
from itertools import combinations, permutations, product
from fractions import Fraction as Q

P, QMARK, U, V = 12, 13, 14, 15
TAXA = tuple(range(12))
LEAVES = tuple(range(16, 28))
SPLITS = dict(zip("abcdefgh", [(0, 4), (0, 5), (0, 6), (1, 3),
                                (2, 8), (5, 10), (7, 9), (9, 11)]))
MARKS = {0: 0, 3: 1, 6: 4, 8: P, 10: 7, 13: QMARK}
INNER_MARKS = {1: U, 5: V}
PROFILE = ["", "abc", "abcd", "abcde", "abce", "bce", "cef", "ef",
           "efg", "fg", "fh", "h", "ce", "f", "c", "e"]


def crosses(a, b):
    i, j = a
    k, l = b
    return len({i, j, k, l}) == 4 and (i < k < j) != (i < l < j)


def incident(a, b):
    return bool(set(a) & set(b)) or crosses(a, b)


def cyclic(items):
    return zip(items, items[1:] + items[:1])


def clique(labels, splits):
    return all(incident(splits[a], splits[b]) for a, b in combinations(set(labels), 2))


def stage(taxa, splits, marks, tape, demands):
    """Derive the polygon and its recursive problem from endpoint events."""
    assert len(set(splits.values())) == len(splits)
    n = len(taxa)
    assert all(0 <= i < j < n for i, j in splits.values())
    reached = {next(iter(splits))}
    for _ in splits:
        reached |= {s for s in splits for t in reached if crosses(splits[s], splits[t])}
    assert reached == splits.keys() and not clique(splits, splits)
    events, names = [], {}
    for i, taxon in enumerate(taxa):
        names[len(events)] = taxon
        row = sorted((((j if i == k else k) - i) % n, s)
                     for s, (k, j) in splits.items() if i in (k, j))
        assert row
        events.extend(s for _, s in reversed(row))
    assert events == tape.split()
    for i, mark in marks.items():
        assert names.setdefault(i, mark) == mark
    assert len(names) == len(set(names.values()))
    length = len(events)

    def arc(i, j):
        return (events + events)[i:j if j > i else j + length]

    def legal(cuts):
        return all(clique(arc(i, j), splits) for i, j in cyclic(cuts))

    used = set()
    for i, j in demands:
        assert not incident(splits[events[i]], splits[events[j]])
        slots = {(i + k) % length for k in range(1, 1 + (j - i) % length)}
        assert slots.isdisjoint(used) and slots.intersection(marks)
        used.update(slots)
    assert len(demands) == len(marks) and legal(list(marks))
    for r in range(1, len(marks)):
        assert not any(legal(cuts) for cuts in combinations(range(length), r))

    cuts, block = [min(marks)], set()
    for k in range(length):
        i = (cuts[0] + k) % length
        if not clique(block | {events[i]}, splits):
            cuts.append(i)
            block.clear()
        block.add(events[i])
    assert cuts == list(marks)

    # Keep a split precisely when its ends fall into different sectors.
    support = defaultdict(list)
    for k, (i, j) in enumerate(cyclic(cuts)):
        for s in arc(i, j):
            support[s].append(k)
    restricted = defaultdict(list)
    for s, (k, j) in support.items():
        if k != j:
            restricted[k, j].extend(s)
    restriction = {"".join(sorted(labels)): pair for pair, labels in restricted.items()}
    border = [(names[i], names[j], "".join(sorted("".join(arc(i, j)))))
              for i, j in cyclic(sorted(names))]
    return border, restriction


def portion(border, x, y):
    starts = [v for v, _, _ in border]
    i, j = starts.index(x), starts.index(y)
    return (border + border)[i:j if j > i else j + len(border)]


def pruning(outer, inner, chord):
    marks = list(MARKS.values())
    faces = [set(portion(inner, x, y) + [chord]) for x, y in [(U, V), (V, U)]]
    faces += [set(portion(outer, x, y) + portion(inner, x, y)) for x, y in cyclic(marks)]
    drops = [inner[i] for i in (1, 3, 5)]
    assert drops == [(U, 1, "ab"), (4, P, "ab"), (V, 7, "f")]

    def adjacent(fs, edge):
        rows = [face for face in fs if edge in face]
        assert len(rows) == 2
        return rows[0] | rows[1]

    def eligible(fs, live):
        return {e for e in live if clique("".join(s for _, _, s in adjacent(fs, e)), SPLITS)}

    # Recompute the adjacent faces after every possible permitted deletion.
    for order in permutations(drops):
        fs, live = list(faces), set(inner)
        for i, e in enumerate(order):
            assert eligible(fs, live) == set(order[i:])
            joined = adjacent(fs, e) - {e}
            fs = [f for f in fs if e not in f] + [joined]
            live.remove(e)
        assert not eligible(fs, live)
    return drops


def lengths(edges, vertices, prices):
    d = {(x, y): 0 if x == y else float("inf") for x in vertices for y in vertices}
    for x, y, labels in edges:
        d[x, y] = d[y, x] = min(d[x, y], sum(prices[s] for s in labels))
    for k in vertices:
        for i in vertices:
            for j in vertices:
                d[i, j] = min(d[i, j], d[i, k] + d[k, j])
    return d


def route_checks(graph, border, terminals, pairs):
    assert len(pairs) == len(border)
    for edge, (s, t) in zip(border, pairs):
        assert s != t and s in terminals and t in terminals
        seen = [s]
        for x in seen:
            for a, b, labels in graph:
                if x in (a, b) and set(labels) <= set(PROFILE[x]) ^ set(PROFILE[t]):
                    if x == s:
                        assert (a, b, labels) == edge
                    y = b if a == x else a
                    if y not in seen:
                        seen.append(y)
        assert t in seen
    d = lengths(graph, set(terminals) | {x for a, b, _ in graph for x in (a, b)},
                dict.fromkeys(SPLITS, 1))
    for edge, (s, t) in zip(border, pairs):
        remaining = [e for e in graph if e != edge]
        after = lengths(remaining, {x for a, b, _ in graph for x in (a, b)},
                        dict.fromkeys(SPLITS, 1))
        assert after[s, t] > d[s, t] == len(set(PROFILE[s]) ^ set(PROFILE[t]))


def turn(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def layout(outer, graph):
    coords = {x: (i, i*i) for i, (x, _, _) in enumerate(outer)}
    coords.update({U: (2, 11), V: (4, 21)})
    for i in TAXA:
        x, y = coords[i]
        coords[16 + i] = 2*x - 5, 2*y - 48
    assert len(set(coords.values())) == len(coords)
    for i, j in cyclic(LEAVES):
        assert all(turn(coords[i], coords[j], p) > 0
                   for v, p in coords.items() if v not in (i, j))
    for i, j, _ in graph:
        assert all(turn(coords[i], coords[j], p) != 0
                   for v, p in coords.items() if v not in (i, j))
    for (i, j, _), (k, l, _) in combinations(graph, 2):
        a, b, c, d = [coords[v] for v in (i, j, k, l)]
        assert turn(a, b, c)*turn(a, b, d) >= 0 or turn(c, d, a)*turn(c, d, b) >= 0
    assert {x for x in coords if sum(x in (a, b) for a, b, _ in graph) == 1} == set(LEAVES)


def components(vertices, graph, skip):
    pending = set(vertices)
    groups = set()
    while pending:
        queue = [pending.pop()]
        for x in queue:
            for a, b, labels in graph:
                if skip in labels or x not in (a, b):
                    continue
                y = b if a == x else a
                if y in pending:
                    pending.remove(y)
                    queue.append(y)
        groups.add(frozenset(queue))
    return groups


def check_subdivisions(graph, prices):
    old = set(range(28))
    coarse = {s: components(old, graph, s) for s in prices}
    assert len(components(old, graph, "?")) == 1
    assert {frozenset([U]), frozenset([V])} <= coarse["c"]
    assert len(coarse["c"]) == 4
    assert {g.intersection(LEAVES) for g in coarse["c"] if g.intersection(LEAVES)} == {
        frozenset(LEAVES[1:7]), frozenset(LEAVES) - frozenset(LEAVES[1:7])}
    for choices in product(*(permutations(tags) for _, _, tags in graph)):
        edges, nodes = [], set(old)
        for i, ((a, b, _), order) in enumerate(zip(graph, choices)):
            chain = [a] + [(i, k) for k in range(len(order) - 1)] + [b]
            nodes.update(chain)
            edges.extend(zip(chain, chain[1:], order))
        for s, groups in coarse.items():
            parts = components(nodes, edges, s)
            assert len(parts) == len(groups) and {p & old for p in parts} == groups
        for t in (U, V):
            assert not next(p for p in components(nodes, edges, "c") if t in p).intersection(LEAVES)
    # Relabelling within budgets cannot use a surviving label on a cheap exit.
    for a, b, labels in graph:
        budget = sum(prices[s] for s in labels)
        if (a in (U, V)) != (b in (U, V)):
            assert {s for s, price in prices.items() if price <= budget} == {"c"}


def check_cascade():
    outer, child = stage(TAXA, SPLITS, MARKS, "c b a d e d a b f c g e g h f h",
                         [(2, 3), (5, 6), (6, 8), (9, 10), (11, 13), (15, 0)])
    assert child == {"ab": (0, 2), "c": (0, 3), "e": (1, 4), "f": (3, 5)}
    inner, base = stage(list(MARKS.values()), child, INNER_MARKS,
                        "c ab e ab c f e f", [(1, 5), (5, 1)])
    assert base == {"ce": (0, 1)}
    chord = (U, V, "ce")
    assert [x for x, _, _ in outer] == [0, 1, 2, 3, 4, 5, P, 6, 7, 8, 9, QMARK, 10, 11]
    assert [x for x, _, _ in inner] == [0, U, 1, 4, P, V, 7, QMARK]
    assert all(set(tags) == set(PROFILE[a]) ^ set(PROFILE[b]) for a, b, tags in outer + inner + [chord])
    assert all(set(PROFILE[i]) == {s for s, (a, b) in SPLITS.items() if a < i <= b} for i in TAXA)
    drops = pruning(outer, inner, chord)
    core = outer + [e for e in inner if e not in drops] + [chord]
    route_checks(inner + [chord], inner, MARKS.values(), [
        (0, 1), (1, 0), (1, 4), (4, P), (P, 7), (7, P), (7, QMARK), (0, QMARK)])
    route_checks(core, outer, TAXA, [
        (1, 0), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 5), (6, 7),
        (7, 8), (8, 9), (9, 0), (10, 7), (10, 11), (0, 11)])
    singletons = {chr(65+i): tuple(sorted([i, (i-1) % 12])) for i in TAXA}
    assert all(not crosses(gap, pair) for gap in singletons.values()
               for pair in (SPLITS | singletons).values())
    graph = core + [(i, leaf, label) for i, leaf, label in zip(TAXA, LEAVES, singletons)]
    layout(outer, graph)
    prices = {s: 1 if s == "c" else 2 for s in SPLITS | singletons}
    check_subdivisions(graph, prices)
    unit = dict.fromkeys(prices, 1)
    d0 = lengths(outer + inner + [chord], range(16), unit)
    d1 = lengths(core, range(16), unit)
    assert all(d0[x, y] == d1[x, y] for x, y in combinations(TAXA, 2))
    assert lengths(graph, range(28), unit)[16, 21] == 7
    for w in [unit, prices, {s: Q(k+1, 5) for k, s in enumerate(prices)}]:
        dist = lengths(graph, range(28), w)
        assert dist[16, 21] > sum(w[s] for s in "bceAF")


if __name__ == "__main__":
    check_cascade()
    print("Nested partitions, pruning, perimeter, leaves, lengths and failed cuts verified.")
