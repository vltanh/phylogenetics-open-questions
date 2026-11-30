#!/usr/bin/env python3
"""Independent exact checks on actual finite multigraphs.

This is a regression/counterexample search, not the proof.  Host edges are
indexed, so parallel edges in a card remain distinct support choices.
Only Python's standard library is used.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import json


def degree(edges):
    d = Counter()
    for a, b in edges:
        d[a] += 1
        d[b] += 1
    return d


def support(edges, mask):
    return tuple(e for i, e in enumerate(edges) if mask >> i & 1)


def admissible(edges, terminals):
    return all(v in terminals for v, d in degree(edges).items() if d == 1)


def connected(edges):
    if not edges:
        return False
    vertices = set(sum((list(e) for e in edges), []))
    seen = {next(iter(vertices))}
    while True:
        more = {v for e in edges if seen.intersection(e) for v in e}
        if more <= seen:
            return seen == vertices
        seen |= more


def delete_leaf(edges, x):
    """Return actual card edges and each card edge's original edge indices."""
    at_x = [i for i, e in enumerate(edges) if x in e]
    assert len(at_x) == 1
    pendant = at_x[0]
    p = next(v for v in edges[pendant] if v != x)
    survivors = [(e, (i,)) for i, e in enumerate(edges) if i != pendant]
    at_p = [(j, e, ids) for j, (e, ids) in enumerate(survivors) if p in e]
    if degree(edges)[p] == 3:
        assert len(at_p) == 2
        (i, e, ids), (j, f, jds) = at_p
        a = next(v for v in e if v != p)
        b = next(v for v in f if v != p)
        survivors = [z for h, z in enumerate(survivors) if h not in (i, j)]
        survivors.append(((a, b), ids + jds))
    return tuple(e for e, _ in survivors), tuple(ids for _, ids in survivors), pendant


def reduce_degree_two(edges):
    edges = list(edges)
    while True:
        d = degree(edges)
        choices = [v for v, n in d.items() if n == 2 and (v, v) not in edges]
        if not choices:
            return tuple(edges)
        p = min(choices)
        ids = [i for i, e in enumerate(edges) if p in e]
        assert len(ids) == 2
        a = next(v for v in edges[ids[0]] if v != p)
        b = next(v for v in edges[ids[1]] if v != p)
        edges = [e for i, e in enumerate(edges) if i not in ids]
        edges.append((a, b))


@lru_cache(None)
def canonical_topology(edges, all_terminals):
    """Exact labelled-terminal multigraph homeomorphism key.

    Isolated cycles are retained as loops.  All internal relabellings are
    considered, so this does not use a heuristic graph hash.
    """
    edges = reduce_degree_two(edges)
    vertices = set(sum((list(e) for e in edges), []))
    internal = sorted(vertices - set(all_terminals))
    offset = max(all_terminals, default=-1) + 1
    best = None
    for order in permutations(internal):
        rename = {v: offset + i for i, v in enumerate(order)}
        encoded = tuple(sorted(tuple(sorted((rename.get(a, a), rename.get(b, b))))
                               for a, b in edges))
        if best is None or encoded < best:
            best = encoded
    return best if best is not None else ()


def histogram(edges, terminals, all_terminals):
    ans = Counter()
    for mask in range(1 << len(edges)):
        chosen = support(edges, mask)
        if not admissible(chosen, terminals):
            continue
        used = tuple(sorted(v for v, d in degree(chosen).items()
                            if d == 1 and v in terminals))
        shape = canonical_topology(chosen, all_terminals)
        ans[(len(used), used, shape)] += 1
    return ans


def check_host(edges, terminals):
    terminals = frozenset(terminals)
    names = tuple(sorted(terminals))
    assert connected(edges)
    d = degree(edges)
    assert {v for v, n in d.items() if n == 1} == terminals
    assert all(n != 2 for n in d.values())
    original = histogram(edges, terminals, names)
    deck = Counter()
    local_checks = 0
    for x in names:
        card, origins, pendant = delete_leaf(edges, x)
        card_terms = terminals - {x}
        hist = histogram(card, card_terms, names)
        deck.update(hist)
        expected = Counter({key: val for key, val in original.items() if x not in key[1]})
        assert hist == expected, (edges, x, hist - expected, expected - hist)
        image = set()
        for mask in range(1 << len(card)):
            chosen = support(card, mask)
            if not admissible(chosen, card_terms):
                continue
            lift = sum(1 << old for j, old_ids in enumerate(origins)
                       if mask >> j & 1 for old in old_ids)
            assert not (lift >> pendant & 1)
            lifted = support(edges, lift)
            assert admissible(lifted, terminals)
            assert canonical_topology(lifted, names) == canonical_topology(chosen, names)
            assert lift not in image
            image.add(lift)
            local_checks += 1
        avoid = {m for m in range(1 << len(edges))
                 if not (m >> pendant & 1) and admissible(support(edges, m), terminals)}
        assert image == avoid
    for key in original.keys() | deck.keys():
        k = key[0]
        assert deck[key] == (len(terminals) - k) * original[key]
    return local_checks, len(original)


def hosts():
    """All connected cores on up to four internal vertices, with 3--5 leaves,
    subject to a modest edge cap, plus larger cyclic and mixed-degree hosts.
    Core labels are distinguished here; repeated isomorphic hosts are harmless.
    """
    for n in range(3, 6):
        for m in range(1, 5):
            pairs = list(combinations(range(m), 2))
            for mask in range(1 << len(pairs)):
                core = support(pairs, mask)
                if m > 1 and (not connected(core) or len(degree(core)) != m):
                    continue
                dc = degree(core)
                for assignment in product(range(n + 1), repeat=m):
                    if sum(assignment) != n:
                        continue
                    if any(dc[i] + assignment[i] < 3 for i in range(m)):
                        continue
                    edges = [(a + n, b + n) for a, b in core]
                    x = 0
                    for i, count in enumerate(assignment):
                        for _ in range(count):
                            edges.append((x, i + n))
                            x += 1
                    if len(edges) <= 10:
                        yield tuple(edges), frozenset(range(n))
    for n in (5, 6):
        yield tuple([(n + i, n + (i + 1) % n) for i in range(n)] +
                    [(i, n + i) for i in range(n)]), frozenset(range(n))


def necessity_examples():
    # In a three-leaf star, deleting one leaf suppresses the center.  A support
    # consisting of just one other edge has an unlabelled endpoint at the
    # center, so it has no corresponding card support.  This is precisely the
    # excluded one-sided local configuration.
    star = ((0, 3), (1, 3), (2, 3))
    card, _, _ = delete_leaf(star, 0)
    assert len(card) == 1
    assert not admissible(((1, 3),), {0, 1, 2})
    # A triangle with one pendant leaf at each vertex gives a two-edge circle
    # in each card.  Replacing parallel edges by a single edge destroys it.
    triangle = ((3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5))
    card, _, _ = delete_leaf(triangle, 0)
    assert sorted(tuple(sorted(e)) for e in card).count((4, 5)) == 2


def main():
    necessity_examples()
    total = 0
    local = 0
    types = 0
    for edges, terminals in hosts():
        checks, patterns = check_host(edges, terminals)
        total += 1
        local += checks
        types += patterns
    print(json.dumps({"hosts": total, "local_bijection_pairs": local,
                      "host_pattern_entries": types,
                      "status": "all exact identities passed"}, indent=2))


if __name__ == "__main__":
    main()
