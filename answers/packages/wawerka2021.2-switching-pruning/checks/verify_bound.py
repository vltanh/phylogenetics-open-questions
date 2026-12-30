"""Cross-check flags, traces and certificates by enumerating small networks."""

from __future__ import annotations

import json
from collections import Counter
from itertools import combinations, pairwise, product
from pathlib import Path

from bound import certify, removal_flags, solve


def fixture(name):
    return json.loads(Path(__file__).with_name(name + ".json").read_text())


def orders(example):
    r = example["root"]
    arcs = example["arcs"]
    vertices = {r, *(u for edge in arcs for u in edge)}
    parents = {v: [a for a, b in arcs if b == v] for v in vertices}
    children = {u: [b for a, b in arcs if a == u] for u in vertices}
    seen = set()
    order = []
    while seen != vertices:
        v = min(v for v in vertices - seen if set(parents[v]) <= seen)
        order.append(v)
        seen.add(v)
    return order, parents, children


def words(gene, paths):
    if isinstance(gene, str):
        yield from paths[gene]
        return
    a, b = gene
    yield from product(words(a, paths), words(b, paths))


def trace(gene, assignment):
    """Unfolded vertices are tuples of all original vertices from the root."""
    images = []
    visits = {}
    total = 0

    def descend(node, tips):
        nonlocal total
        if isinstance(node, str):
            common = tips
        else:
            i, p = descend(node[0], tips[0])
            j, q = descend(node[1], tips[1])
            overlap = 0
            for a, b in zip(p, q):
                if a != b:
                    break
                overlap += 1
            assert overlap
            common = p[:overlap]
            for k, child in ((i, p), (j, q)):
                visits[len(images), k] = child[overlap - 1 :]
                total += len(child) - overlap - 1
        images.append(common[-1])
        return len(images) - 1, common

    descend(gene, assignment)
    return tuple(images), tuple(sorted(visits.items())), total


def raw_paths(chosen, order, leaves):
    paths = {order[0]: (order[0],)}
    for v in order[1:]:
        paths[v] = paths[chosen[v]] + (v,)
    return {l: [paths[l]] for l in leaves}


def switched(chosen, order, leaves):
    words = raw_paths(chosen, order, leaves)
    live = {v for paths in words.values() for v in paths[0]}
    degree = Counter(chosen[v] for v in live if v in chosen)
    trimmed = {
        l: [tuple(v for v in paths[0] if degree[v] != 1)] for l, paths in words.items()
    }
    return words, trimmed, live, degree


def actual(gene, switched_tree):
    raw, trimmed, _, _ = switched_tree
    return (
        *trace(gene, next(words(gene, raw)))[:2],
        trace(gene, next(words(gene, trimmed)))[2],
    )


def audit(example, genes):
    leaves = example["leaves"]
    order, parents, children = orders(example)
    trees = [
        (chosen, switched(chosen, order, leaves))
        for sel in product(*(parents[v] for v in order[1:]))
        for chosen in [dict(zip(order[1:], sel, strict=True))]
    ]
    counts, flags = removal_flags(order, children, parents, leaves)
    for u in order:
        assert (counts[u] > 0) == all(u in live for _, (_, _, live, _) in trees)
        for v in children[u]:
            expected = min(
                deg[u] > 1
                for sel, (_, _, live, deg) in trees
                if sel[v] == u and v in live
            )
            assert flags[u, v] == expected
        assert any(flags[u, v] == 0 for v in children[u]) == any(
            deg[u] == 1 for _, (_, _, _, deg) in trees
        )
    all_paths = {order[0]: [(order[0],)]}
    for v in order[1:]:
        all_paths[v] = [prefix + (v,) for u in parents[v] for prefix in all_paths[u]]
    for gene in genes:
        solutions = {actual(gene, t) for _, t in trees}
        optimum = min(dc for _, _, dc in solutions)
        outcomes = {}
        for assignment in words(gene, all_paths):
            image, arcs, _ = trace(gene, assignment)
            score = -len(arcs)
            trace_edges = []
            for (a, b), route in arcs:
                score += int(len(route) > 1) + sum(
                    flags[e] for e in pairwise(route[1:])
                )
                trace_edges.append({"from": a, "to": b, "path": route})
            certificate = certify(order, children, parents, leaves, flags, trace_edges)
            item = (image, arcs, score)
            assert certificate["exact"] == (item in solutions), (example, gene, item)
            if certificate["exact"]:
                assert item == actual(
                    gene, switched(certificate["parent"], order, leaves)
                )
            outcomes[image, arcs] = score
        assert all(outcomes[image, arcs] <= dc for image, arcs, dc in solutions)
        result = solve(example | {"gene": gene})
        t = result["trace"]
        bounds = result["lower_bound"]
        arcs = tuple(
            sorted(((e["from"], e["to"]), tuple(e["path"])) for e in t["edges"])
        )
        assert (
            outcomes[tuple(t["image"]), arcs]
            == bounds
            == min(outcomes.values())
            <= optimum
        )
        if result["trace_certificate"]["exact"]:
            assert optimum == bounds


def ranked():
    for n in range(1, 7):
        vertices = tuple(map(str, range(n)))
        options = [
            list(combinations(vertices[:v], 1)) + list(combinations(vertices[:v], 2))
            for v in range(1, n)
        ]
        for choices in product(*options):
            arcs = [(u, str(v)) for v, ps in enumerate(choices, 1) for u in ps]
            leaves = [v for v in vertices if not any(u == v for u, _ in arcs)]
            yield {"root": "0", "arcs": arcs, "leaves": leaves}, n


def main():
    for net, n in ranked():
        leaves = net["leaves"]
        genes = (
            list(leaves) + list(product(leaves, repeat=2))
            if n < 6
            else [(leaves[0], leaves[-1])]
        )
        if n < 6:
            genes.extend((x, (y, z)) for x, y, z in product(leaves, repeat=3))
        audit(net, genes)
    for name in ("network", "gap"):
        fixture_net = fixture(name)
        taxa = fixture_net["leaves"]
        audit(fixture_net, [((a, b), (c, d)) for a, b, c, d in product(taxa, repeat=4)])
        result = solve(fixture_net)
        assert result["lower_bound"] == 0
        assert result["trace_certificate"]["exact"] == (name == "network")
        assert solve(fixture_net | {"gene": ["c", "c"]})["lower_bound"] == -2
    assert "x" in solve(fixture("network"))["can_prune"]
    for patch in (
        {"gene": "missing"},
        {"gene": ["a"]},
        {"leaves": ["a", "a", "b", "c"]},
        {"arcs": [["r", "a"], ["r", "a"]]},
        {"root": "x"},
        {"arcs": [["r", "r"]]},
    ):
        try:
            solve(fixture("network") | patch)
        except ValueError:
            continue
        raise AssertionError(patch)
    print(
        "Visibility, all local charges, explicit switchings, all unfolded assignments and tightness passed."
    )


if __name__ == "__main__":
    main()
