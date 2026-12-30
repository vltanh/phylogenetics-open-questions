"""Count rooted trees and nonempty proper clusters by canonical leaf sets."""
from itertools import product
import argparse
import json
from pathlib import Path


def keys(children, labels):
    """Yield the reduced hierarchy for each switching of a rooted DAG."""
    parents = {v: [] for v in children}
    for u, row in children.items():
        if len(set(row)) != len(row):
            raise ValueError("Repeated child")
        for v in row:
            if v not in parents:
                raise ValueError("Supply a row for every vertex")
            parents[v].append(u)
    tips = {v for v in children if not children[v]}
    if set(labels) != tips or len(set(labels.values())) != len(tips):
        raise ValueError("Provide distinct labels exactly at the leaves")
    degree = {v: len(row) for v, row in parents.items()}
    order = [v for v, n in degree.items() if n == 0]
    if len(order) != 1:
        raise ValueError("Expected one root")
    for u in order:
        for v in children[u]:
            degree[v] -= 1
            if degree[v] == 0:
                order.append(v)
    if len(order) != len(children):
        raise ValueError("Directed cycle")
    bits = {v: 1 << i for i, v in enumerate(sorted(tips, key=labels.get))}
    retics = [v for v in order if len(parents[v]) > 1]
    for choices in product(*(parents[v] for v in retics)):
        selected = dict(zip(retics, choices))
        below = {}
        for u in reversed(order):
            mask = bits.get(u, 0)
            for v in children[u]:
                if selected.get(v, u) == u:
                    mask |= below[v]
            below[u] = mask
        yield frozenset(below.values()) - {0}


def enumerate_outputs(children, labels):
    trees, clusters = set(), set()
    whole = (1 << len(labels)) - 1
    for key in keys(children, labels):
        trees.add(key)
        clusters.update(key - {whole})
    return trees, clusters


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("network", type=Path)
    parser.add_argument("--sets", action="store_true", help="show the leaf sets in each key")
    args = parser.parse_args()
    data = json.loads(args.network.read_text())
    trees, clusters = enumerate_outputs(data["children"], data["labels"])
    result = {"trees": len(trees), "proper_clusters": len(clusters)}
    if args.sets:
        names = sorted(data["labels"].values())

        def decode(mask):
            return [name for i, name in enumerate(names) if (mask >> i) & 1]

        result["tree_keys"] = sorted([decode(s) for s in sorted(k)] for k in trees)
        result["clusters"] = [decode(s) for s in sorted(clusters)]
    print(json.dumps(result, indent=2))
