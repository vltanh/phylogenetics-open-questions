"""Independent cycle enumeration and rooted path-multiset comparisons."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
import json
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from edge_mu import Graph, Scaffold


def independent_mu(graph):
    def from_vertex(v):
        tally = Counter()
        pending = [v]
        while pending:
            u = pending.pop()
            if u in graph.labels:
                tally[graph.labels[u]] += 1
            else:
                pending.extend(graph.outgoing[u])
        return tuple(tally[k] for k in graph.alphabet)

    result = Counter(
        ("h" if graph.indegree[v] > 1 else "t", from_vertex(v))
        for _, v in graph.arcs
    )
    result["r", from_vertex(graph.root)] += 1
    return result


def raw_distance(a, b):
    return sum(abs(a[key]-b[key]) for key in set(a) | set(b))


def order_pairs(outlets):
    return sorted({
        tuple(sorted((perm[:k], perm[k:])))
        for perm in permutations(outlets) for k in range(len(perm)+1)
    })


def one_blob(q):
    children = tuple(range(3, q+4))
    return Graph(
        0, ((0,1), (0,2), *((2,v) for v in children)),
        {v: j for j, v in enumerate((1, *children))},
    )


def two_blobs(q, r):
    first = tuple(range(4, q+3))
    second = tuple(range(q+3, q+r+4))
    return Graph(
        0, ((0,3), (0,1), (1,2), *((1,v) for v in first), *((2,v) for v in second)),
        {v: j for j, v in enumerate((3, *first, *second))},
    )


def options(scaffold):
    return {
        b: order_pairs([x for x in scaffold.graph.outgoing[b] if x != h])
        for b, h in scaffold.hybrid_exits.items()
    }


def valid_network(graph, blobs):
    assert graph.indegree[graph.root] == 0 and len(graph.outgoing[graph.root]) == 2
    assert sum(indegree == 2 for indegree in graph.indegree.values()) == blobs
    for v in graph.order[1:]:
        assert (graph.indegree[v], len(graph.outgoing[v])) in {(1, 0), (1, 2), (2, 1)}


def loss_table(profile):
    return [(independent_mu(n), weight) for n, weight in profile]


def objective(graph, inputs):
    rep = independent_mu(graph)
    return sum(w * raw_distance(rep, item) for item, w in inputs)


def fixed_trials(rng, stats):
    examples = [(one_blob(q), (2,)) for q in range(1, 7)]
    examples += [(two_blobs(q, r), (1,2)) for q, r in ((2,2), (3,2), (4,3), (3,4))]
    for graph, blobs in examples:
        for _ in range(5):
            fixed = Scaffold(graph, {b: rng.choice(graph.outgoing[b]) for b in blobs})
            profile = []
            for _ in range(7):
                varied = Scaffold(graph, {b: rng.choice(graph.outgoing[b]) for b in blobs})
                choices = {b: rng.choice(c) for b, c in options(varied).items()}
                network = varied.expand(choices)
                valid_network(network, len(blobs))
                assert network.representation() == independent_mu(network)
                stats["independent_path_representations"] += 1
                profile.append((network, F(rng.randint(1, 4), rng.randint(1, 3))))
            profile.append((graph, F(3, 2)))
            oracle = loss_table(profile)
            chosen, cost = fixed.median(profile)
            reconstructed = fixed.expand(chosen)
            valid_network(reconstructed, len(blobs))
            assert cost == objective(reconstructed, oracle)
            candidates = options(fixed)
            best = None
            for pairsets in product(*candidates.values()):
                item = fixed.expand(dict(zip(candidates, pairsets)))
                valid_network(item, len(blobs))
                score = objective(item, oracle)
                best = score if best is None else min(best, score)
                stats["candidate_completions_enumerated"] += 1
            assert best == cost
            stats["exact_median_profiles"] += 1


def hybrid_coupling(stats):
    graph = two_blobs(3, 2)
    h_outer = graph.outgoing[1][1]
    child_ports = graph.outgoing[2]
    outer_leaf = graph.outgoing[1][-1]
    ordinary = tuple(v for v in graph.outgoing[1] if v not in (h_outer, 2, outer_leaf))
    a_choice = ((2, outer_leaf, *ordinary), ())
    b_choice = ((outer_leaf,), (2, *ordinary))
    states = {}
    for j, h_inner in enumerate(child_ports[:2]):
        scaffold = Scaffold(graph, {1: h_outer, 2: h_inner})
        local = options(scaffold)[2][0]
        states[0,j] = scaffold.expand({1: a_choice, 2: local})
        states[1,j] = scaffold.expand({1: b_choice, 2: local})
    profile = loss_table([(states[0,0], 1)])
    table = [[objective(states[i,j], profile) for j in range(2)] for i in range(2)]
    assert table == [[0, 14], [2, 14]]
    assert table[0][0] + table[1][1] != table[0][1] + table[1][0]
    stats["variable_hybrid_nonseparability"] += 1


if __name__ == "__main__":
    stats = Counter()
    fixed_trials(random.Random(20261204), stats)
    hybrid_coupling(stats)
    print(json.dumps(stats, indent=2, sort_keys=True))
