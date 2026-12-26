"""Independent checks of the flow construction on small binary cubes."""

from itertools import combinations
from random import Random

import networkx as nx

from check import all_costs
from general import general_tree, solve, hamming


def oracle(rows, costs):
    edges, info = solve(rows)
    graph = nx.Graph()
    graph.add_nodes_from(rows)
    graph.add_edges_from(edges)
    assert nx.is_tree(graph) and len(edges) == graph.number_of_edges()
    assert all(hamming(a, b) == 1 for a, b in edges)
    varying = 0
    for v in rows:
        varying |= v ^ rows[0]
    d = varying.bit_count()
    k = costs[sum(1 << v for v in rows)]
    q = k - d
    assert 0 <= q and k <= len(edges)
    assert info["removed"] <= 2*q
    assert info["lp"] <= 6*q + 1e-6
    assert info["dropped"] <= 4*info["lp"] + 1e-6
    assert info["labels"] <= (24*q + 1) * (3*q + 1)
    assert len(edges) <= d + 1920*q * sum(1/i for i in range(1, info["labels"]+1))


def main():
    for d in range(1, 4):
        costs = all_costs(d)
        for k in range(1, 2**d+1):
            for subset in combinations(range(2**d), k):
                oracle(list(subset), costs)
    rng = Random(745)
    costs = all_costs(4)
    for k in range(2, 9):
        for _ in range(10):
            oracle(sorted(rng.sample(range(16), k)), costs)
    for rows in [[0, 1, 2, 3, 12, 13, 14, 15], [0, 3, 5, 6, 9, 10, 12, 15]]:
        oracle(rows, costs)
    assert general_tree(["", ""])[0] == []
    rows = ["00101", "00111", "11000", "11011", "00100", "01010"]
    assert all(max(hamming(int(x, 2), int(y, 2)) for y in rows) > 2 for x in rows)
    edges, info = general_tree(rows)
    assert nx.is_tree(nx.Graph(edges)) and set(rows) <= set(nx.Graph(edges))
    assert all(hamming(int(x, 2), int(y, 2)) == 1 for x, y in edges)
    elongated = ["1" + "".join(c*2 for c in x) for x in rows]
    edges, _ = general_tree(elongated)
    assert nx.is_tree(nx.Graph(edges)) and set(elongated) <= set(nx.Graph(edges))
    print("The small-cube optima and the flow, partition and cut bounds passed.")


if __name__ == "__main__":
    main()
