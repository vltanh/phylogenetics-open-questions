"""Differential tests against a shortest path calculation on live populations."""

from collections import deque
from itertools import combinations, product
import json
from pathlib import Path

from transfer import certificate, clusters, minimum, tree


def all_trees(taxa):
    if len(taxa) == 1:
        yield next(iter(taxa))
        return
    x = min(taxa)
    for k in range(len(taxa) - 1):
        for a in combinations(sorted(taxa - {x}), k):
            left = {x, *a}
            for u in all_trees(left):
                for v in all_trees(taxa - left):
                    yield u, v


def frontiers(species, gene):
    """Process free binary joins in arbitrary order and charge one per replacement."""
    parent, join, tips = {}, {}, {}
    labels = clusters(gene)[-1]
    index = {x: i for i, x in enumerate(sorted(labels))}

    def parse(t, gene_side, nodes):
        nodes.append(t)
        x = len(nodes)
        if isinstance(t, str):
            if gene_side:
                index[t] = x
            else:
                tips[x] = index.get(t, 0)
            return x
        u, v = (parse(y, gene_side, nodes) for y in t)
        if gene_side:
            join[u, v] = join[v, u] = x
        else:
            parent[u, v] = parent[v, u] = x
        return x

    gene_root = parse(gene, True, [])
    species_root = parse(species, False, [])
    start = tuple(sorted(tips.items()))
    dist = {start: 0}
    todo = deque([(0, start)])
    while todo:
        value, state = todo.popleft()
        if dist[state] != value:
            continue
        if state == ((species_root, gene_root),):
            return value

        def push(data, cost):
            key = tuple(sorted(data.items()))
            score = value + cost
            if key not in dist or score < dist[key]:
                dist[key] = score
                if cost:
                    todo.append((score, key))
                else:
                    todo.appendleft((score, key))

        for (u, a), (v, b) in combinations(state, 2):
            if a and b and (a, b) not in join:
                continue
            older = join[a, b] if a and b else a or b
            data = dict(state)
            if (u, v) in parent:
                pair = data.copy()
                del pair[u], pair[v]
                pair[parent[u, v]] = older
                push(pair, 0)
            if a:
                push({**data, u: 0, v: older}, 1)
            if b:
                push({**data, u: older, v: 0}, 1)
    raise AssertionError("No path")


def independent_replay(s, g, result):
    """Rebuild the gene genealogy by contracting free species forks at each gap."""
    full = tree(result["species"])
    names = clusters(s)[-1]
    assert {z & names for z in clusters(full) if z & names} == set(clusters(s))
    assert clusters(full)[-1] - names == set(result["unsampled"])
    assert len(result["unsampled"]) <= result["minimum"] == len(result["backwards"])
    gap = {frozenset(z["vertex"]): z["after"] for z in result["gaps"]}
    frontier, forks = {}, []

    def parse(t):
        if isinstance(t, str):
            f = frozenset([t])
            frontier[f] = f & names
            return f
        a, b = map(parse, t)
        forks.append((a, b))
        return a | b

    root = parse(full)
    family = set(frontier.values())
    for i in range(result["minimum"] + 1):
        for a, b in forks:
            if gap[a | b] == i:
                frontier[a | b] = frontier.pop(a) | frontier.pop(b)
                family.add(frontier[a | b])
        if i < result["minimum"]:
            event = result["backwards"][i]
            a, b = (frozenset(event[j]) for j in ("recipient", "donor"))
            assert a != b and frontier[a]
            frontier[b] |= frontier[a]
            frontier[a] = frozenset()
            family.add(frontier[b])
    assert frontier == {root: names}
    assert family - {frozenset()} == set(clusters(g))


def compare():
    trees = list(all_trees(set("ABCD")))
    expanded = list(all_trees(set("ABCDX")))
    for s in trees:
        family = set(clusters(s))
        ext = [e for e in expanded if {a - {"X"} for a in clusters(e) if a - {"X"}} == family]
        assert len(ext) == 7
        for g in trees:
            result = minimum(s, g)
            independent_replay(s, g, result)
            cost = frontiers(s, g)
            assert cost == result["minimum"], (s, g, cost, result)
            assert (minimum(s, g, bound=1) is None) == (cost > 1)
            # With cost at most two, any strict improvement has at most one event.
            expanded_cost = cost
            if cost > 1 and any(frontiers(t, g) == 1 for t in ext):
                expanded_cost = 1
            ghost = minimum(s, g, ghosts=True)
            independent_replay(s, g, ghost)
            assert ghost["minimum"] == expanded_cost, (s, g, ghost)

    more = list(all_trees(set("ABCDE")))
    for s, g in product(more[::17], more[::29]):
        result = minimum(s, g)
        independent_replay(s, g, result)
        assert result["minimum"] == frontiers(s, g)


def benchmark():
    """Recompute the gene columns in Maddison's Table 1, p. 529."""
    def comb(word):
        if len(word) == 1:
            return word
        return word[0], comb(word[1:])

    genes = [comb("ABCD"), (("A", "C"), ("B", "D")), comb("CABD")]
    names = "ABCD ACBD ADBC BACD BCAD BDCA CABD CBAD CDBA DABC DBAC DCBA".split()
    species = [comb(s) for s in names]
    species.extend((tuple(t[:2]), tuple(t[2:])) for t in ("ABCD", "ACBD", "ADCB"))
    expected = [(0, 1, 2), (1, 1, 1), (1, 1, 2), (1, 1, 2), (2, 1, 1),
                (2, 1, 2), (1, 1, 0), (2, 1, 1), (2, 1, 1), (1, 1, 2),
                (2, 1, 2), (2, 1, 1), (1, 2, 1), (1, 0, 1), (1, 2, 1)]
    drops = {(0, 2), (2, 2), (4, 0), (5, 0)}
    for allow in (False, True):
        scores = {}
        for i, s in enumerate(species):
            row = [minimum(s, g, ghosts=allow)["minimum"] for g in genes]
            assert row == [v - int(allow and (i, j) in drops)
                           for j, v in enumerate(expected[i])], (s, row)
            scores[s] = 3*row[0] + 3*row[1] + 4*row[2]
        assert min(scores.values()) == 6
        assert [s for s, value in scores.items() if value == 6] == [genes[2]]


def boundaries():
    assert minimum("a", "a")["minimum"] == 0
    assert minimum(("a", "b"), ("b", "a"))["minimum"] == 0
    for s, g in [(("a", "a"), "a"), (("a", "b"), "a"), (("a", "b", "c"), "a")]:
        try:
            minimum(s, g)
        except ValueError:
            continue
        raise AssertionError((s, g))
    s = (("a", "b"), ("c", "d"))
    word = [(frozenset("ab"), frozenset("d")), (frozenset("b"), frozenset("c"))]
    try:
        certificate(s, set("abcd"), word)
    except ValueError:
        pass
    else:
        raise AssertionError("Crossed chronology allowed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    boundaries()
    benchmark()
    compare()
    example = json.loads(Path(__file__).with_name("example.json").read_text())
    for ghosts in (False, True):
        a = minimum(**example, ghosts=ghosts)
        assert a["minimum"] == (1 if ghosts else 2)
        print("Allow unsampled tips", ghosts, a["minimum"], a["backwards"])
    print("Chronology, bounded search, independent live frontiers and witness replay passed.")
