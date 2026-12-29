"""Exhaustive four-label comparison to independent tree/cycle decompositions."""

import sys
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from decompose import (
    analyze,
    cell_key,
    exact_plan,
    level_one,
    profile,
    read_table,
    universal,
)
from topology import generators, materialize, paths


def tree_triples(tree):
    if isinstance(tree, int):
        return {tree}, set()
    left, lt = tree_triples(tree[0])
    right, rt = tree_triples(tree[1])
    triples = lt | rt
    for side, other in ((left, right), (right, left)):
        triples.update(
            (a, b, c) for a, b in combinations(sorted(side), 2) for c in other
        )
    return left | right, triples


def masks(trips):
    return frozenset((cell_key(a, b, c), c) for a, b, c in trips)


def cherry(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return (a, b)


def chain(xs, bottom):
    for x in reversed(xs):
        bottom = cherry(x, bottom)
    return bottom


def partitions(xs):
    if not xs:
        yield ()
        return
    x, *rest = xs
    for p in partitions(rest):
        yield ((x,),) + p
        for i in range(len(p)):
            yield p[:i] + ((x,) + p[i],) + p[i + 1 :]


@lru_cache(None)
def oracle_families(labels, k):
    """Return sets of switched trees, by binary root forks or a root gall."""
    if len(labels) == 1:
        return {frozenset(labels)}
    result = set()
    for parts in partitions(labels):
        if len(parts) < 2:
            continue
        if len(parts) == 2:
            for left, right in product(*(oracle_families(c, k) for c in parts)):
                result.add(frozenset(product(left, right)))
        elif k == 1:
            for perm in permutations(parts):
                for j in range(len(parts) - 1):
                    for families in product(*(oracle_families(c, k) for c in perm)):
                        ts = set()
                        for chosen in product(*families):
                            left, right, bottom = chosen[:j], chosen[j:-1], chosen[-1]
                            ts.add(cherry(chain(left, bottom), chain(right, None)))
                            ts.add(cherry(chain(left, None), chain(right, bottom)))
                        result.add(frozenset(ts))
    return result


@lru_cache(None)
def possible(labels, k):
    return {
        masks(set().union(*(tree_triples(t)[1] for t in f)))
        for f in oracle_families(tuple(labels), k)
    }


def graph_profile(network):
    leaves = network["leaves"]
    parents = {}
    for u, v in network["arcs"]:
        parents.setdefault(v, []).append(u)
    assert len(set(map(tuple, network["arcs"]))) == len(network["arcs"])
    assert all(u > v for u, v in network["arcs"])
    assert len(set(leaves.values())) == len(leaves)
    assert all(len(ps) in (1, 2) for ps in parents.values())
    root = network["root"]
    assert root not in parents
    graph = {}
    for u, v in network["arcs"]:
        graph.setdefault(u, []).append(v)
    for u, vs in graph.items():
        assert len(vs) == (1 if len(parents.get(u, [])) == 2 else 2)
    assert set(parents) - set(graph) == set(leaves)
    assert all(len(parents[v]) == 1 for v in leaves)
    retics = [v for v, ps in parents.items() if len(ps) == 2]
    # Tarjan block extraction counts hybrids in each undirected block.
    adj = {v: set() for v in set(parents) | {root}}
    for u, v in network["arcs"]:
        adj[u].add(v)
        adj[v].add(u)
    order, stack, levels = {}, [], [0]

    def blocks(u, parent):
        order[u] = len(order)
        low = order[u]
        for v in adj[u]:
            if v == parent:
                continue
            if v not in order:
                stack.append((u, v))
                child = blocks(v, u)
                low = min(low, child)
                if child >= order[u]:
                    block = set()
                    while True:
                        edge = stack.pop()
                        block.update(edge)
                        if edge == (u, v):
                            break
                    if len(block) >= 3:
                        levels.append(len(block.intersection(retics)))
            elif order[v] < order[u]:
                stack.append((u, v))
                low = min(low, order[v])
        return low

    blocks(root, None)
    assert len(order) == len(adj) and max(levels) == network["level"]
    displayed = set()
    for selected in product(*(parents[v] for v in retics)):
        choices = dict(zip(retics, selected))

        def visit(u, choices=choices):
            if u in leaves:
                return leaves[u]
            sub = [visit(v) for v in graph[u] if v not in choices or choices[v] == u]
            if len(sub) == 2:
                return cherry(*sub)
            return sub[0] if sub else None

        displayed.update(tree_triples(visit(root))[1])
    return masks(displayed)


def all_widths(cells, xs):
    # Enumerate subsets and representatives independently of the closure algorithm.
    widths = set()
    for size in range(2, len(xs)):
        for part in combinations(xs, size):
            block = frozenset(part)
            other = xs - block
            if any(
                cells[cell_key(x, y, z)] != {z}
                for x, y in combinations(part, 2)
                for z in other
            ):
                continue
            for r in part:
                if all(
                    {r if z == x else z for z in cells[cell_key(x, a, b)]}
                    <= cells[cell_key(r, a, b)]
                    for x in part
                    for a, b in combinations(other, 2)
                ):
                    widths.update(
                        max(u, v)
                        for u in all_widths(cells, block)
                        for v in all_widths(cells, other | {r})
                    )
    return widths or {len(xs)}


@lru_cache(None)
def two_reticulations():
    """Grow the internal vertices from the root. Assign leaf labels at the end."""
    found = set()

    def visit(slots, edges, trees, hybrids, node):
        def extend(parents, out, t, h):
            left = list(slots)
            for p in parents:
                left.remove(p)
            visit(
                left + [node] * out,
                edges + [(p, node) for p in parents],
                t,
                h,
                node + 1,
            )

        if trees:
            for p in set(slots):
                extend([p], 2, trees - 1, hybrids)
        if hybrids:
            for p, q in combinations(sorted(set(slots)), 2):
                extend([p, q], 1, trees, hybrids - 1)
        if trees or hybrids:
            return
        assert len(slots) == 4
        parents = {}
        for u, v in edges:
            parents.setdefault(v, []).append(u)
        choices = {v: ps for v, ps in parents.items() if len(ps) == 2}
        observed = set()
        for pair in product(*choices.values()):
            chosen = dict(zip(choices, pair))
            below = [[] for _ in range(node)]
            for i, u in enumerate(slots):
                below[u].append(i)
            for u, v in reversed(edges):
                if chosen.get(v, u) == u:
                    below[u].append(subtree(below[v]))
            observed.update(tree_triples(subtree(below[0]))[1])
        if masks(observed) not in found:
            for perm in permutations(range(4)):
                found.add(masks((perm[a], perm[b], perm[c]) for a, b, c in observed))

    def subtree(parts):
        return cherry(*parts) if len(parts) == 2 else (parts[0] if parts else None)

    visit([0, 0], [], 4, 2, 1)
    return found


def has_proper_sn(xs, cells):
    return any(
        all(
            cells[cell_key(a, b, c)] == {c}
            for a, b in combinations(group, 2)
            for c in set(xs) - set(group)
        )
        for size in (2, 3)
        for group in combinations(xs, size)
    )


def exhaustive():
    leaves = tuple(range(4))
    keys = list(combinations(leaves, 3))
    outcomes = [0, 0]
    outputs = 0
    strict = 0
    for obs in product(range(1, 8), repeat=4):
        trips = []
        for key, bits in zip(keys, obs):
            for i, z in enumerate(key):
                if bits >> i & 1:
                    trips.append((*[t for t in key if t != z], z))
        data = analyze(leaves, trips)
        seen = masks(trips)
        cells = read_table(leaves, trips)
        assert data["adaptive_width"] <= data["width"]
        assert all_widths(cells, frozenset(leaves)) == {data["adaptive_width"]}
        assert data["optimal_network"] is not None
        assert (level_one(cells, leaves) is not None) == any(
            seen <= q for q in possible(leaves, 1)
        )
        for k in range(2):
            fits = any(seen <= q for q in possible(leaves, k))
            local = all(
                any(
                    masks(f["triplets"]) <= q
                    for q in possible(tuple(sorted(f["labels"])), k)
                )
                for f in data["factors"]
            )
            assert fits == local
            assert fits == (exact_plan(cells, leaves, k) is not None)
            assert fits == all(
                any(
                    masks(f["triplets"]) <= q
                    for q in possible(tuple(sorted(f["labels"])), k)
                )
                for f in data["adaptive_factors"]
            )
            outcomes[k] += fits
        cap_two = (
            has_proper_sn(leaves, cells)
            or fits
            or any(seen <= q for q in two_reticulations())
        )
        assert (data["optimal_network"]["level"] <= 2) == cap_two
        network = data["optimal_network"]
        assert set(network["leaves"].values()) == set(leaves)
        assert seen <= graph_profile(network)
        assert all(
            (network["level"] <= k) == any(seen <= q for q in possible(leaves, k))
            for k in range(2)
        )
        outputs += 1
        for f in data["factors"]:
            for part in f["parts"]:
                if len(part) == 2:
                    u, v = set(leaves) - set(part)

                    def ext(x, u=u, v=v, seen=seen):
                        return {
                            z if z != x else -1
                            for key, z in seen
                            if key == cell_key(x, u, v)
                        }

                    if ext(part[0]) != ext(part[1]):
                        strict += 1
    assert strict
    print("2401 four-label profiles, feasible at caps 0 and 1:", *outcomes)
    print(
        "checked emitted networks:",
        outputs,
        "strict-dominance block occurrences:",
        strict,
    )


def more():
    rng = Random(20261201)
    for n in range(3, 15):
        r = n - 1
        triples = []
        for x, y, z in combinations(range(n), 3):
            triples.append((y, z, x))
            if z == r:
                triples.append((x, y, r))
        data = analyze(list(range(n)), triples)
        assert data["width"] == data["adaptive_width"] == n
        net = data["optimal_network"]
        assert net["level"] == 1 and graph_profile(net) == masks(triples)
    for n in range(3, 12, 2):
        triples = [(0, 1, 2), (1, 2, 0), (0, 2, 1)]
        for m in range(3, n, 2):
            for a, b in combinations(range(m), 2):
                triples.extend([(a, b, m), (a, b, m + 1)])
            bits = rng.randint(1, 7)
            for a in range(m):
                cell = [a, m, m + 1]
                for i, z in enumerate(cell):
                    if bits >> i & 1:
                        triples.append((*[t for t in cell if t != z], z))
        data = analyze(list(range(n)), triples)
        assert data["width"] == 3
        assert data["optimal_network"]["level"] == 2
        assert masks(triples) <= graph_profile(data["optimal_network"])

    for m in range(2, 13):
        b, u, v = m, m + 1, m + 2
        labels = list(range(m + 3))
        triples = list(combinations(range(m + 1), 3))
        triples += [(a, c, d) for a, c in combinations(range(m + 1), 2) for d in (u, v)]
        triples += [(0, v, u), (b, v, u)] + [(a, u, v) for a in range(1, m + 1)]
        data = analyze(labels, triples)
        assert data["width"] == m + 1 and data["adaptive_width"] == 3
        assert data["optimal_network"]["level"] == 1
        assert masks(triples) <= graph_profile(data["optimal_network"])
    for m in range(3, 10):
        assert len(profile(m, universal(m))) == m * (m - 1) * (m - 2) // 2
    for obs in [[(0, 1, True)], [(0.0, 1, 2)], [(0, 0, 1)], [], [(1, 2, 3)]]:
        try:
            read_table([0, 1, 2], obs)
        except ValueError:
            continue
        raise AssertionError(obs)
    labels = (-19, 11, 25, 66, 75)
    for _ in range(70):
        triples = []
        for cell in combinations(labels, 3):
            for z in rng.sample(cell, rng.randint(1, 3)):
                triples.append((*[a for a in cell if a != z], z))
        cells = read_table(labels, triples)
        data = analyze(labels, triples)
        assert all_widths(cells, frozenset(labels)) == {data["adaptive_width"]}
        assert (level_one(cells, labels) is not None) == any(
            masks(triples) <= q for q in possible(labels, 1)
        )
    # A conflicting three-leaf cell forces level at least two. The remaining
    # cells force the whole set into a single adaptive factor.
    triples = [(x, y, z) for x, y, z in combinations(labels, 3)]
    a, b, c, d, e = labels
    triples.extend([(a, c, b), (b, c, a), (a, d, c), (a, e, d)])
    assert analyze(labels, triples)["optimal_network"] is None
    network = analyze(labels, triples, exact=True)["optimal_network"]
    assert network["level"] == 2 and masks(triples) <= graph_profile(network)
    print(
        "Recursive widths, gall recognition, universal witnesses and exact search passed"
    )


def compressed():
    assert [len(generators(r)) for r in (1, 2, 3)] == [1, 4, 65]
    for m in range(4, 13):
        labels = list(range(m + 1))
        skeleton = [(y, z, x) for x, y, z in combinations(range(m), 3)]
        skeleton += [(x, y, m) for x, y in combinations(range(m), 2)]
        for full in [True, False]:
            triples = skeleton + [
                (y, m, x) for x, y in combinations(range(m), 2) if full or y == x + 1
            ]
            data = analyze(labels, triples, cap=1)
            assert data["adaptive_width"] == m + 1
            assert data["parameter"] == (2 if full else m + 1)
            assert data["feasible"] and masks(triples) <= graph_profile(
                data["optimal_network"]
            )
            assert not analyze(labels, triples, cap=0)["feasible"]
            if full:
                cells = read_table(labels, triples)
                assert [list(range(m)), [m]] == paths(cells, labels, labels)
    for shape in generators(2):
        sizes = [1] * (sum(map(len, shape)) + sum(not c for c in shape))
        sizes[1], sizes[2] = 12, 13
        words = []
        n = 0
        for i in sizes:
            words.append(list(range(n, n + i)))
            n += i
        labels = [-37 * i + 11 for i in range(n)]
        built = materialize(shape, words)
        triples = [(labels[x], labels[y], labels[z]) for x, y, z in profile(n, built)]
        graph = {
            "root": n + len(built) - 1,
            "leaves": dict(enumerate(labels)),
            "arcs": [(u, v) for u, children in enumerate(built, n) for v in children],
            "level": 2,
        }
        assert masks(triples) == graph_profile(graph)
        assert not analyze(labels, triples, cap=1)["feasible"]
        data = analyze(labels, triples, cap=2)
        assert data["feasible"] and data["adaptive_width"] == n
        assert data["parameter"] == len(words)
        assert sorted(map(len, data["adaptive_factors"][0]["chains"])) == sorted(sizes)
        net = data["optimal_network"]
        assert net["level"] == 2 and masks(triples) <= graph_profile(net)
    for bad in (-1, True, 0.0):
        try:
            analyze([0, 1], [], cap=bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    print("Level caps, long paths, restored witnesses and omitted observations passed")


if __name__ == "__main__":
    exhaustive()
    more()
    compressed()
