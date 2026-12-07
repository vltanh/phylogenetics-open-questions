"""Enumerate small ranked graphs, topology neighbors and unfolded scenarios."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
import sys

from search import RankedTree, dlt, join, labels, neighbors, search, tree

# The fixed-graph package contains the direct unfolded-tree occurrence oracle.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gorecki2004.4-leaf-occurrences"))
from verify import all_scenarios
sys.path.pop(0)


def topologies(taxa):
    if len(taxa) == 1:
        yield taxa[0]
        return
    for k in range(len(taxa) - 1):
        for other in combinations(taxa[1:], k):
            left = (taxa[0], *other)
            right = tuple(x for x in taxa if x not in left)
            for a in topologies(left):
                for b in topologies(right):
                    yield join(a, b)


def proper_clusters(t):
    def clusters(s):
        if isinstance(s, tuple):
            yield frozenset(labels(s))
            for child in s:
                yield from clusters(child)

    return set(clusters(t)) - {frozenset(labels(t))}


def independent_host(backbone, moves, wanted):
    """Build cuts simultaneously and prune by root paths before normalization."""
    ranks = backbone.rank
    root = 0

    def time_at(vertex):
        if isinstance(vertex, int):
            return 2 * ranks.get(vertex, backbone.slots)
        return 2 * vertex[0] + 1

    cuts = {}
    transfer = {}
    for slot, source, target in moves:
        donor, recipient = (slot, "d"), (slot, "r")
        assert source != target
        assert donor not in transfer
        cuts.setdefault(source, []).append(donor)
        cuts.setdefault(target, []).append(recipient)
        transfer[donor] = recipient
    adj = {node: [] for node in backbone.children}
    for upper, branches in backbone.children.items():
        for lower in branches:
            path = [upper, *sorted(cuts.get(lower, ()), key=time_at), lower]
            for a, b in zip(path, path[1:]):
                assert time_at(a) < time_at(b)
                adj.setdefault(a, []).append(b)
    for a, b in transfer.items():
        assert time_at(a) == time_at(b) and len(adj[a]) == len(adj[b]) == 1

    parent = {v: u for u, children in adj.items() for v in children}

    def root_path(v):
        nodes = [v]
        while v != root:
            v = parent[v]
            nodes.append(v)
        return nodes

    paths = [root_path(v) for v, label in backbone.names.items() if label in wanted]
    common = set(paths[0]).intersection(*paths[1:])
    restricted_root = next(v for v in paths[0] if v in common)
    keep = set().union(*(set(path[: path.index(restricted_root) + 1]) for path in paths))
    transfer = {a: b for a, b in transfer.items() if a in keep and b in keep}
    graph = {}

    @cache
    def build(v):
        if v in backbone.names:
            graph[v] = backbone.names[v]
            return v
        children = [build(u) for u in adj[v] if u in keep]
        if v in transfer:
            graph[v] = ("donor", children[0], build(transfer[v]))
        elif len(children) == 2:
            graph[v] = ("speciation", *children)
        else:
            result, = children
            return result
        return v

    return graph, build(restricted_root)


def exact_score(backbone, moves, genes, costs, rule):
    total = Fraction(0)
    for gene in genes:
        wanted = labels(gene)
        host, root = independent_host(backbone, moves, wanted)
        minimum = min(score for score, _, _ in all_scenarios(gene, host, root, costs, rule))
        graph, initial = backbone.host(moves, wanted)
        assert dlt.score(gene, graph, initial, costs, loss_rule=rule) == minimum
        total += minimum
    return total


def audit():
    for taxa in ("abc", "abcd", "abcde"):
        trees = list(topologies(taxa))
        clades = {t: proper_clusters(t) for t in trees}
        for t in trees:
            expected = {u for u in trees if len(clades[t] ^ clades[u]) == 2}
            assert set(neighbors(t)) == expected

    cases = [
        [("a", "a")],
        [(("a", "b"), "c"), (("b", "c"), "a"), ("c", "b")],
        [(("a", "d"), ("c", "b")), (("b", "c"), "a"), (("d", "a"), "d")],
    ]
    for data in cases:
        genes = [tree(g) for g in data]
        for rule in ("2004", "2018"):
            costs = (Fraction(4, 3), Fraction(3, 4), Fraction(5, 6))
            for broad in (False, True):
                # At width above the total state count and with zero NNI rounds, the
                # beam covers every legal decoration with at most the requested depth.
                width, rounds = (10000, 0) if broad else (2, 2)
                result = search(genes, 2, width, rounds, costs, loss_rule=rule)
                backbone = RankedTree(result["tree"])
                moves = result["transfers"]
                assert len(moves) <= 2
                assert result["score"] == exact_score(backbone, moves, genes, costs, rule)
                zero_rounds = search(genes, 2, width, 0, costs, loss_rule=rule)
                assert result["score"] <= zero_rounds["score"]
                if broad:
                    space = (
                        decorated
                        for k in range(3)
                        for decorated in combinations(backbone.choices, k)
                        if len({slot for slot, _, _ in decorated}) == k
                    )
                    assert result["score"] == min(
                        exact_score(backbone, moves, genes, costs, rule) for moves in space
                    )

    for invalid in ("abc", [], iter(())):
        try:
            search(invalid)
        except ValueError:
            pass
        else:
            raise AssertionError("expected an invalid gene collection to be rejected")
    print("Independent ranked graph, rooted NNI and unfolded score checks passed.")


if __name__ == "__main__":
    audit()
