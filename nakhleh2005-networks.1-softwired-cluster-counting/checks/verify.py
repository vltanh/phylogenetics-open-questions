#!/usr/bin/env python3
"""Independent exact checks for the softwired-cluster counting construction.

Only Python's standard library is used. The graph oracle enumerates actual
switchings and computes their leaf descendants; it does not use the count formula.
"""
from __future__ import annotations

import argparse
import itertools
import json
from dataclasses import dataclass
from pathlib import Path


@dataclass
class Network:
    children: dict[str, list[str]]
    leaves: dict[str, str]
    times: dict[str, int]

    @property
    def parents(self):
        result = {v: [] for v in self.children}
        for u, children in self.children.items():
            for v in children:
                result[v].append(u)
        return result


def network_from_multigraph(n: int, edges: list[tuple[int, int]]) -> Network:
    """Build a simple binary temporal normal network; parallel input edges allowed."""
    if n < 1 or any(not (0 <= u < n and 0 <= v < n and u != v)
                    for u, v in edges):
        raise ValueError("Require n >= 1 and distinct valid endpoints per edge")
    children: dict[str, list[str]] = {}
    leaves: dict[str, str] = {}
    times: dict[str, int] = {}

    def node(v, t, leaf=None):
        children[v] = []
        times[v] = t
        if leaf is not None:
            leaves[v] = leaf

    def arc(u, v):
        children[u].append(v)

    last = n + len(edges) + 2
    node("root", 0)
    for side in (0, 1):
        node(f"a{side}", last, f"a{side}")
        for i in range(n):
            node(f"s{side}:{i}", i + 1)
        arc("root", f"s{side}:0")
        for i in range(n):
            arc(f"s{side}:{i}", f"s{side}:{i+1}" if i+1<n else f"a{side}")

    for i in range(n):
        node(f"r:{i}", i + 1)
        node(f"x:{i}", last, f"x:{i}")
        for side in (0, 1):
            arc(f"s{side}:{i}", f"r:{i}")
        incident = [j for j, e in enumerate(edges) if i in e]
        for j in incident:
            node(f"v:{i}:{j}", n + j + 2)
        arc(f"r:{i}", f"v:{i}:{incident[0]}" if incident else f"x:{i}")
        for a, j in enumerate(incident):
            arc(f"v:{i}:{j}", f"v:{i}:{incident[a+1]}" if a+1<len(incident)
                else f"x:{i}")

    for j, (u, v) in enumerate(edges):
        node(f"q:{j}", n + j + 2)
        node(f"y:{j}", last, f"y:{j}")
        arc(f"v:{u}:{j}", f"q:{j}")
        arc(f"v:{v}:{j}", f"q:{j}")
        arc(f"q:{j}", f"y:{j}")
    return Network(children, leaves, times)


def topological_order(net: Network):
    parents = net.parents
    remaining = {v: len(ps) for v, ps in parents.items()}
    ready = [v for v, d in remaining.items() if not d]
    order = []
    for u in ready:
        order.append(u)
        for v in net.children[u]:
            remaining[v] -= 1
            if not remaining[v]:
                ready.append(v)
    assert len(order) == len(net.children), "directed cycle"
    return order


def verify_network(net: Network, n: int, m: int):
    parents = net.parents
    topo = topological_order(net)
    assert topo[0] == "root"
    assert len(net.children) == 4*n + 4*m + 3
    assert len(net.leaves) == n + m + 2
    assert len(set(net.leaves.values())) == len(net.leaves)
    assert sum(len(ps)==2 for ps in parents.values()) == n+m
    for u, cs in net.children.items():
        assert len(cs) == len(set(cs)), "parallel network arcs"
        if u == "root":
            assert (len(parents[u]), len(cs)) == (0, 2)
        elif u in net.leaves:
            assert (len(parents[u]), len(cs)) == (1, 0)
        elif len(parents[u]) == 2:
            assert len(cs) == 1
        else:
            assert (len(parents[u]), len(cs)) == (1, 2)
        if cs:
            assert any(len(parents[v]) == 1 for v in cs), "not tree-child"
        for v in cs:
            if len(parents[v]) == 2:
                assert net.times[u] == net.times[v]
            else:
                assert net.times[u] < net.times[v]
    # Compute descendants without using the construction's stage structure.
    descendants = {}
    for u in reversed(topo):
        descendants[u] = set().union(*(descendants[v] | {v}
                                      for v in net.children[u]))
        for v in net.children[u]:
            assert not any(v in descendants[w] for w in net.children[u] if w != v), \
                "shortcut arc"
    return topo, parents


def switching_clusters(net: Network, check_suppression=False):
    """The oracle: distinct nonempty proper clusters in all actual switchings."""
    topo = topological_order(net)
    parents = net.parents
    retics = [v for v, ps in parents.items() if len(ps) == 2]
    leaf_bits = {v: 1 << i for i, v in enumerate(net.leaves)}
    full = (1 << len(leaf_bits)) - 1
    all_clusters = set()
    assignments = 0
    for bits in itertools.product((0, 1), repeat=len(retics)):
        chosen = {v: parents[v][bit] for v, bit in zip(retics, bits)}
        descendants = {}
        active = {}
        for u in reversed(topo):
            active[u] = [v for v in net.children[u] if v not in chosen or chosen[v] == u]
            descendants[u] = leaf_bits.get(u, 0)
            for v in active[u]:
                descendants[u] |= descendants[v]
            assert descendants[u], "tree-child switching created an unlabelled sink"
        proper = set(descendants.values()) - {full}
        if check_suppression:
            # A displayed tree is obtained by suppressing degree-two vertices.
            retained = {v for v in active if len(active[v]) != 1}
            assert proper == {descendants[v] for v in retained} - {full}
        all_clusters.update(proper)
        assignments += 1
    return len(all_clusters), assignments


def cut_partition(n: int, edges: list[tuple[int, int]]) -> int:
    return sum(1 << sum(((a >> u) & 1) != ((a >> v) & 1) for u, v in edges)
               for a in range(1 << n))


def formula_count(n: int, edges: list[tuple[int, int]]) -> int:
    degrees = [0]*n
    for u, v in edges:
        degrees[u] += 1
        degrees[v] += 1
    return 2*cut_partition(n, edges) + sum(1 << d for d in degrees) + len(edges)


def amplify_independent_set_instance(n: int, edges: list[tuple[int, int]]):
    k = n + 2
    # f=n is the reference spin. Edge occurrences retain their identities.
    triangle_edges = [(x, y) for u, v in edges for x, y in ((n, u), (u, v), (v, n))]
    thick_edges = [e for e in triangle_edges for _ in range(k)]
    return n+1, thick_edges, k


def decode_independent_sets(n: int, edges: list[tuple[int, int]], cluster_count: int):
    gn, ge, k = amplify_independent_set_instance(n, edges)
    degrees = [0]*gn
    for u, v in ge:
        degrees[u] += 1
        degrees[v] += 1
    numerator = cluster_count - sum(1 << d for d in degrees) - len(ge)
    assert numerator >= 0
    return numerator // (1 << (2*k*len(edges) + 2))


def independent_sets(n: int, edges: list[tuple[int, int]]):
    return sum(all(not (((a >> u) & 1) and ((a >> v) & 1)) for u, v in edges)
               for a in range(1 << n))


def simple_graphs(n):
    possible = list(itertools.combinations(range(n), 2))
    for code in range(1 << len(possible)):
        yield [e for j, e in enumerate(possible) if (code >> j) & 1]


def run(full: bool):
    checked = switches = 0
    for n in range(1, 5):
        for es in simple_graphs(n):
            net = network_from_multigraph(n, es)
            verify_network(net, n, len(es))
            observed, s = switching_clusters(net, check_suppression=True)
            assert observed == formula_count(n, es), (n, es, observed)
            checked += 1
            switches += s
    for n, es in [(2, [(0,1)]*k) for k in range(1, 8)] + [
        (4, [(0,1),(0,1),(1,2),(2,0),(2,0)]),
        (4, [(0,1),(1,2),(2,3),(3,0),(0,2),(0,2)]),
        (5, [(0,1),(1,2),(2,3),(3,4),(4,0)])]:
        net = network_from_multigraph(n, es)
        verify_network(net, n, len(es))
        observed, s = switching_clusters(net)
        assert observed == formula_count(n, es)
        checked += 1
        switches += s
    reductions = 0
    for n in range(0, 6):
        for es in simple_graphs(n):
            gn, ge, _ = amplify_independent_set_instance(n, es)
            z = formula_count(gn, ge)
            assert decode_independent_sets(n, es, z) == independent_sets(n, es)
            verify_network(network_from_multigraph(gn, ge), gn, len(ge))
            reductions += 1
    # A fully enumerated oracle instance of the one-query reduction.
    n, es = 2, [(0,1)]
    gn, ge, _ = amplify_independent_set_instance(n, es)
    observed, s = switching_clusters(network_from_multigraph(gn, ge))
    assert decode_independent_sets(n, es, observed) == 3
    switches += s
    checked += 1
    result = {"formula_networks": checked, "switchings_enumerated": switches,
              "independent_set_reductions": reductions,
              "small_reduction_source": {"n": 2, "edges": [[0,1]],
                  "clusters": observed, "independent_sets": 3},
              "checks": ["binary degrees", "unique leaves", "acyclicity", "tree-child",
                  "no shortcuts", "explicit temporal times", "proper cluster formula",
                  "degree-two suppression", "one-query independent-set decoding"]}
    print(json.dumps(result, indent=2))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    result = run(args.full)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+"\n")
