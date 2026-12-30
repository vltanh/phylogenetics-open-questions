"""Raw deck decoder and exact checks against iterative graph suppression."""

import random
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, product


@dataclass
class Diagram:
    parents: dict[int, tuple[int, ...]]
    leaves: dict[int, int]

    def copy(self):
        return Diagram(dict(self.parents), dict(self.leaves))

    def degrees(self):
        incoming = {v: len(ps) for v, ps in self.parents.items()}
        outgoing = Counter(self.leaves.values())
        for ps in self.parents.values():
            outgoing.update(ps)
        return incoming, outgoing

    def valid(self):
        vertices = set(self.parents)
        if not set(self.leaves.values()) <= vertices:
            return False
        if any(not set(ps) <= vertices for ps in self.parents.values()):
            return False
        incoming, outgoing = self.degrees()
        if any(
            outgoing[v] == 0 or (incoming[v] == 1 and outgoing[v] == 1)
            for v in vertices
        ):
            return False
        todo = {v: len(ps) for v, ps in self.parents.items()}
        children = defaultdict(list)
        for v, ps in self.parents.items():
            for p in ps:
                children[p].append(v)
        queue = [v for v, d in todo.items() if d == 0]
        seen = 0
        while queue:
            v = queue.pop()
            seen += 1
            for w in children[v]:
                todo[w] -= 1
                if todo[w] == 0:
                    queue.append(w)
        return seen == len(vertices)

    def raw_card(self, x):
        incoming, outgoing = self.degrees()
        p = self.leaves[x]
        result = self.copy()
        del result.leaves[x]
        if incoming[p] == 1 and outgoing[p] == 2:
            q = self.parents[p][0]
            del result.parents[p]
            result.parents = {
                v: tuple(q if u == p else u for u in ps)
                for v, ps in result.parents.items()
            }
            result.leaves = {y: q if u == p else u for y, u in result.leaves.items()}
        return result

    def renamed(self, rng):
        old = list(self.parents)
        new = rng.sample(range(100, 100 + 20 * max(1, len(old))), len(old))
        mp = dict(zip(old, new))
        return Diagram(
            {mp[v]: tuple(mp[p] for p in ps) for v, ps in self.parents.items()},
            {x: mp[p] for x, p in self.leaves.items()},
        )


def reconstruct(cards):
    """Return the diagram and a certificate for a promised complete valid deck."""
    if len(cards) < 4:
        raise ValueError("At least four leaf labels are required")
    for x, card in cards.items():
        _, outgoing = card.degrees()
        sinks = [v for v in card.parents if outgoing[v] == 0]
        if sinks:
            assert len(sinks) == 1
            result = card.copy()
            result.leaves[x] = sinks[0]
            return result, (x,)

    sample = list(cards)[:4]
    for z, w in combinations(sample, 2):
        seen = {}
        for x in cards:
            if x in (z, w):
                continue
            key = cards[z].leaves[x], cards[w].leaves[x]
            if key in seen:
                y = seen[key]
                pz, pw = key
                iz, oz = cards[z].degrees()
                iw, ow = cards[w].degrees()
                assert iz[pz] == iw[pw]
                suppressed = iz[pz] == 1 and oz[pz] == ow[pw] == 2
                result = cards[x].copy()
                parent = result.leaves[y]
                if suppressed:
                    fresh = max(result.parents, default=-1) + 1
                    result.parents[fresh] = (parent,)
                    result.leaves[y] = fresh
                    result.leaves[x] = fresh
                else:
                    result.leaves[x] = parent
                return result, (x, z, w)
            seen[key] = x
    raise ValueError("No determining witness in the supplied cards")


@dataclass
class Graph:
    nodes: dict
    edges: Counter

    def copy(self):
        return Graph(dict(self.nodes), Counter(self.edges))

    def remove(self, v):
        del self.nodes[v]
        self.edges = Counter({e: n for e, n in self.edges.items() if v not in e})

    def indegree(self, v):
        return sum(n for (u, w), n in self.edges.items() if w == v)

    def outdegree(self, v):
        return sum(n for (u, w), n in self.edges.items() if u == v)


def graph_of(diagram):
    graph = Graph({("i", v): None for v in diagram.parents}, Counter())
    for v, ps in diagram.parents.items():
        for p in ps:
            graph.edges[("i", p), ("i", v)] += 1
    for x, p in diagram.leaves.items():
        graph.nodes["l", x] = x
        graph.edges[("i", p), ("l", x)] += 1
    return graph


def literal_card(graph, x):
    """Independent generic vertex deletion and iterative (1,1) suppression."""
    result = graph.copy()
    result.remove(("l", x))
    while True:
        unary = next(
            (
                v
                for v in result.nodes
                if result.nodes[v] is None
                and result.indegree(v) == result.outdegree(v) == 1
            ),
            None,
        )
        if unary is None:
            return result
        parent = next(u for (u, w), n in result.edges.items() if w == unary and n)
        child = next(w for (u, w), n in result.edges.items() if u == unary and n)
        result.remove(unary)
        result.edges[parent, child] += 1


def equivalent(g, h):
    if len(g.nodes) != len(h.nodes) or sum(g.edges.values()) != sum(h.edges.values()):
        return False
    # Joint colour refinement prunes the exact adjacency search.
    signatures = [
        {v: (G.nodes[v], G.indegree(v), G.outdegree(v)) for v in G.nodes}
        for G in (g, h)
    ]
    colours = None
    for _ in range(len(g.nodes) + 1):
        palette = {}
        new_colours = []
        for sig in signatures:
            new_colours.append(
                {v: palette.setdefault(s, len(palette)) for v, s in sig.items()}
            )
        if Counter(new_colours[0].values()) != Counter(new_colours[1].values()):
            return False
        if colours is not None and len(palette) == len(
            set(colours[0].values()) | set(colours[1].values())
        ):
            colours = new_colours
            break
        colours = new_colours
        signatures = []
        for G, col in zip((g, h), colours):
            signatures.append(
                {
                    v: (
                        col[v],
                        tuple(
                            sorted(
                                (col[u], n) for (u, w), n in G.edges.items() if w == v
                            )
                        ),
                        tuple(
                            sorted(
                                (col[w], n) for (u, w), n in G.edges.items() if u == v
                            )
                        ),
                    )
                    for v in G.nodes
                }
            )
    candidates = {
        v: [w for w in h.nodes if colours[0][v] == colours[1][w]] for v in g.nodes
    }

    def search(mapping, used):
        if len(mapping) == len(g.nodes):
            return all(
                g.edges[u, v] == h.edges[mapping[u], mapping[v]]
                for u in g.nodes
                for v in g.nodes
            )
        u = min(
            (v for v in g.nodes if v not in mapping),
            key=lambda v: sum(w not in used for w in candidates[v]),
        )
        for w in candidates[u]:
            if w in used:
                continue
            if any(
                g.edges[u, v] != h.edges[w, z] or g.edges[v, u] != h.edges[z, w]
                for v, z in mapping.items()
            ):
                continue
            if search({**mapping, u: w}, used | {w}):
                return True
        return False

    return search({}, set())


def verify_one(diagram, rng, totals):
    assert diagram.valid()
    graph = graph_of(diagram)
    labels = sorted(diagram.leaves)
    cards = {}
    for x in labels:
        c = diagram.raw_card(x)
        literal = literal_card(graph, x)
        assert graph_of(c).edges == literal.edges
        assert graph_of(c).nodes == literal.nodes
        cards[x] = c.renamed(rng)
        totals["literal_card_checks"] += 1
    shuffled = rng.sample(list(cards), len(cards))
    decoded, selected = reconstruct({i: cards[i] for i in shuffled})
    assert set(selected[1:]) <= set(shuffled[:4])
    assert len(selected) <= 3
    assert decoded.valid()
    assert equivalent(graph, graph_of(decoded))
    totals["decoder_round_trips"] += 1
    totals["one_card" if len(selected) == 1 else "three_cards"] += 1
    for x, y in combinations(labels, 2):
        witnesses = [
            z
            for z in labels
            if z not in (x, y) and cards[z].leaves[x] == cards[z].leaves[y]
        ]
        sibling = diagram.leaves[x] == diagram.leaves[y]
        assert len(witnesses) == len(labels) - 2 if sibling else len(witnesses) <= 1
        totals["sibling_pair_checks"] += 1
        if sibling:
            original_in, original_out = diagram.degrees()
            flag = (
                original_in[diagram.leaves[x]] == 1
                and original_out[diagram.leaves[x]] == 2
            )
            for z, w in combinations(witnesses, 2):
                iz, oz = cards[z].degrees()
                iw, ow = cards[w].degrees()
                pz, pw = cards[z].leaves[x], cards[w].leaves[x]
                assert iz[pz] == iw[pw]
                assert flag == (iz[pz] == 1 and oz[pz] == ow[pw] == 2)
                totals["suppression_checks"] += 1


def exhaustive(n, max_internal, multiplicity, rng, totals):
    for m in range(1, max_internal + 1):
        positions = [(u, v) for v in range(m) for u in range(v)]
        for entries in product(range(multiplicity + 1), repeat=len(positions)):
            parents = {v: [] for v in range(m)}
            for (u, v), count in zip(positions, entries):
                parents[v].extend([u] * count)
            parents = {v: tuple(ps) for v, ps in parents.items()}
            for attachment in product(range(m), repeat=n):
                d = Diagram(parents, dict(enumerate(attachment)))
                if d.valid():
                    verify_one(d, rng, totals)


def random_examples(rng, totals, target=200):
    done = 0
    while done < target:
        n = rng.randrange(4, 10)
        m = rng.randrange(4, 13)
        parents = {
            v: tuple(u for u in range(v) if rng.random() < 0.35) for v in range(m)
        }
        leaves = {x: rng.randrange(m) for x in range(n)}
        d = Diagram(parents, leaves)
        if d.valid():
            verify_one(d, rng, totals)
            done += 1


def main():
    rng = random.Random(20261129)
    totals = Counter()
    exhaustive(4, 4, 1, rng, totals)
    exhaustive(5, 3, 1, rng, totals)
    exhaustive(4, 3, 2, rng, totals)
    random_examples(rng, totals)
    assert all(totals[key] for key in ("one_card", "three_cards", "suppression_checks"))
    print(
        "PASS independently renamed raw decks, suppression, siblings and sample decoding"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    main()
