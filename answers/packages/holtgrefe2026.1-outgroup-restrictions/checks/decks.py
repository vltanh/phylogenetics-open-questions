"""Independent ordinary restriction checks for the marked reduction."""

from itertools import combinations, product
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from mixed_graph import Network, components_and_links, edge
from outgroup import (Rooted, decode_cluster, from_outgroup, local_outgroup_candidates,
                      lost_cluster, ordinary_cards, restore_diamond, rootable_taxa,
                      rooted_neighbors)


def rooted_key(net):
    return Network(net.leaves, frozenset(edge(a, b, True) for a, b in net.arcs)).signature()


def validate(net, simple=True):
    parents, children = rooted_neighbors(net.arcs)
    assert not parents[net.root] and len(children[net.root]) == 2
    names = set(net.leaves.values())
    assert names == {v for v in children if not children[v]}
    assert len(names) == len(net.leaves)
    for v in children.keys() - {net.root}:
        assert (len(parents[v]), len(children[v])) in {(1, 2), (2, 1), (1, 0)}
    starts = {net.root}
    seen = set()
    while starts:
        v = starts.pop()
        seen.add(v)
        starts.update(w for w in children[v] if parents[w] <= seen)
    assert seen == set(children)
    groups, links = components_and_links({edge(a, b, True) for a, b in net.arcs})
    if simple:
        assert len(links) == len(names)
        assert sum(len(group) > 1 for group, _ in groups) == 1
    return sum(len(ps) == 2 for ps in parents.values())


def reversal(right):
    ends = ((0, 5), (1, 3)) if right else ((0, 3), (1, 5))
    arcs = ((0, 1), (1, 2), (3, 4), (5, 6), (3, 7), (6, 7), (4, 8), (6, 8),
            (4, 9), (5, 9), (7, 10), (8, 11), (9, 12))
    return Rooted(0, {"a": 2, "b1": 10, "b2": 11, "b3": 12}, frozenset(ends + arcs))


def check_sharpness():
    f, g = reversal(False), reversal(True)
    assert validate(f) == validate(g) == 3
    assert rooted_key(f) != rooted_key(g)
    for Y in combinations(f.leaves, 3):
        assert rooted_key(f.rooted_restriction(Y)) == rooted_key(g.rooted_restriction(Y))
    u, v = f.add_outgroup("o").normalized(), g.add_outgroup("o").normalized()
    assert u.signature() != v.signature()
    for Y in combinations(u.leaves, 4):
        assert u.restricted(Y).signature() == v.restricted(Y).signature()
    labels = {"a": 1, "b": 2, "c": 3}
    f, g = (Rooted(0, labels, frozenset({(0, 4), (0, a), (4, b), (4, 3)}))
            for a, b in ((1, 2), (2, 1)))
    assert rooted_key(f) != rooted_key(g)
    for Y in combinations(labels, 2):
        assert rooted_key(f.rooted_restriction(Y)) == rooted_key(g.rooted_restriction(Y))
    u, v = f.add_outgroup("o").normalized(), g.add_outgroup("o").normalized()
    assert u.signature() != v.signature()
    for Y in combinations(u.leaves, 3):
        assert u.restricted(Y).signature() == v.restricted(Y).signature()


def probe_tests(limit):
    for n in range(3, limit + 1):
        labels = set(range(n))
        for mask in range((1 << n) - 1):
            cluster = {x for x in labels if (mask >> x) & 1}
            for y, z in combinations(labels, 2):
                observations = {}
                for v in (y, z):
                    part = cluster - {v}
                    observations[v] = set() if part == labels - {v} else part
                assert decode_cluster(labels, observations) == cluster


def check_deletions(net):
    level = validate(net)
    assert 1 <= level <= 3
    labels = set(net.leaves)
    assert len(labels) >= level + 2
    marked = net.add_outgroup("o").normalized()
    assert marked.reticulation_count() == level
    assert rooted_key(from_outgroup(marked, "o")) == rooted_key(net)
    cards = {x: marked.restricted((labels - {x}) | {"o"}) for x in labels}
    raw = {x: net.rooted_restriction(labels - {x}) for x in labels}
    lifted = ordinary_cards(cards, "o")
    losses = 0
    for x, t in raw.items():
        validate(t, simple=False)
        assert rooted_key(lifted[x]) == rooted_key(t)
        assert t.add_outgroup("o").normalized().signature() == cards[x].signature()
        cluster = lost_cluster(t)
        if cluster:
            assert level == 3 and cards[x].reticulation_count() == 0
            losses += 1
        for y in labels - {x}:
            sub = t.rooted_restriction(labels - {x, y})
            assert rooted_key(sub) == rooted_key(net.rooted_restriction(labels - {x, y}))
            if not cards[x].reticulation_count():
                rest = labels - {x, y}
                assert lost_cluster(sub) == (cluster - {y} if cluster - {y} != rest else set())
    return losses


def diamond_cases():
    leaves = {"a": 3, "b": 4, "c": 5, "d": 6}
    tree = Rooted(0, leaves, frozenset({(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)}))
    for edge_set in ({"a"}, {"d"}, {"a", "b"}, {"c", "d"}):
        dag = restore_diamond(tree, edge_set)
        parents, children = rooted_neighbors(dag.arcs)
        max_id = max(children)
        p, q, r, x = range(max_id + 1, max_id + 5)
        (u,), (v,) = parents[3], parents[6]
        arcs = dag.arcs - {(u, 3), (v, 6)}
        arcs |= {(u, p), (p, 3), (v, q), (q, 6), (p, r), (q, r), (r, x)}
        yield Rooted(0, leaves | {"x": x}, arcs)


def sample_simple(rng, n, r):
    while True:
        slots = [0, 0]
        arcs = set()
        events = [1] * (n + r - 2) + [2] * r
        rng.shuffle(events)
        for i, degree in enumerate(events, 1):
            if len(set(slots)) < degree:
                break
            for v in rng.sample(sorted(set(slots)), degree):
                arcs.add((v, i))
                slots.remove(v)
            slots.extend([i] * (3 - degree))
        else:
            leaves = {}
            for v in slots:
                i += 1
                arcs.add((v, i))
                leaves[str(i)] = i
            _, cuts = components_and_links({edge(a, b, True) for a, b in arcs})
            if len(cuts) == n:
                return Rooted(0, leaves, frozenset(arcs))


def unmarked():
    # Each parent list describes the non-source reticulation digraph in
    # topological order. Internal vertices on its paths receive side labels.
    yield "one", [(0, 1), (0, 2), (1, 3), (1, 4), (3, 4), (2, 5), (4, 5),
                  (2, 6), (3, 6)], [(4, 5)], [5, 6]
    yield "chain", [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (3, 4),
                    (1, 5), (4, 5)], [(3, 4), (4, 5)], [5]
    yield "fork", [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (1, 5), (4, 5),
                   (2, 6), (4, 6)], [(3, 4), (4, 5), (4, 6)], [5, 6]
    yield "join", [(0, 1), (0, 2), (1, 3), (2, 3), (1, 4), (2, 4),
                   (3, 5), (4, 5)], [(3, 5), (4, 5)], [5]


def check_unmarked():
    cases = {}
    for name, base, paths, sinks in unmarked():
        seen = {}
        for assignment in product(range(len(paths)), repeat=6 - len(sinks)):
            labels = {}
            arcs = set(base)
            i = 7
            for j, v in enumerate(sinks):
                labels[f"b{j}"] = i
                arcs.add((v, i))
                i += 1
            for j, (u, v) in enumerate(paths):
                arcs.remove((u, v))
                for z, chosen in enumerate(assignment):
                    if chosen == j:
                        arcs.update(((u, i), (i, i + 1)))
                        labels[f"a{z}"] = i + 1
                        u = i
                        i += 2
                arcs.add((u, v))
            dag = Rooted(0, labels, frozenset(arcs))
            assert validate(dag) == 3
            net = dag.normalized()
            assert not rootable_taxa(net)
            assert not local_outgroup_candidates(net, 3)
            terminal = {x for x in labels if
                        net.restricted(set(labels) - {x}).reticulation_count() < 3}
            assert terminal == {x for x in labels if x.startswith("b")}
            key = tuple(net.restricted(Y).signature()
                        for Y in combinations(sorted(labels), 4) if terminal <= set(Y))
            assert seen.setdefault(key, net.signature()) == net.signature()
        cases[name] = len(seen)
    return cases


def main():
    check_sharpness()
    probe_tests(9)
    for dag in diamond_cases():
        assert check_deletions(dag) >= 1
    path = Path(__file__).resolve().parents[1] / "examples/diamond-cards.json"
    data = json.loads(path.read_text())
    cards = {x: Network.load(net) for x, net in data["cards"].items()}
    example = ordinary_cards(cards, data["outgroup"])
    dag = next(tree for tree in diamond_cases() if
               lost_cluster(tree.rooted_restriction({"a", "b", "c", "d"})) == {"a", "b"})
    assert set(example) == set(dag.leaves)
    for x, net in example.items():
        assert rooted_key(net) == rooted_key(dag.rooted_restriction(set(dag.leaves) - {x}))
    rng = Random(271828)
    for n, r in ((4, 1), (4, 2), (5, 3), (6, 3)):
        for _ in range(30):
            check_deletions(sample_simple(rng, n, r))
    print(json.dumps({"cluster_trace_limit": 9, "marked_deletions": "pass",
                      "rooted_and_mixed_lower_bounds": "pass",
                      "unmarked_pair_profiles": check_unmarked()}, indent=2))


if __name__ == "__main__":
    main()
