"""Recognize reduction images and construct a network from the triplets alone."""

from itertools import permutations, combinations_with_replacement
from random import Random
from graph_display import displayed
from unweighted_reduction import construct


def atom(x, y, z):
    return frozenset((x, y)), z


def triplets(source, rename):
    return {atom(*(rename[x] for x in t['cherry']), rename[t['outgroup']])
            for t in source['triplets']}


def recover(requests, oriented=False):
    """Return a source and relabelled network, or reject a malformed block system."""
    if not requests:
        return construct({'n': 0, 'arcs': []})
    taxa = set()
    for pair, z in requests:
        if len(pair) != 2 or z in pair:
            raise ValueError("improper triplet")
        taxa.update(pair)
        taxa.add(z)
    for a, c in permutations(sorted(taxa), 2):
        pairs = sorted((next(iter(pair - {a})), z)
                       for pair, z in requests if a in pair and z != c)
        if not pairs or 9 * len(pairs) != len(requests):
            continue
        anchors = {a, c}
        for pair in pairs:
            anchors.update(pair)
        if len(anchors) != 2 + 2 * len(pairs):
            continue
        vertices = sorted(taxa - anchors)
        ids = {x: i for i, x in enumerate(vertices)}
        arcs, labels = [], {'a': a, 'c': c}
        labels.update({f'v{i}': x for x, i in ids.items()})
        for e, (b, z) in enumerate(pairs):
            data = [(u, next(iter(pair - {z}))) for pair, u in requests
                    if z in pair and not (pair & {a, c, b})]
            if len(data) != 1:
                break
            u, v = data[0]
            if u not in ids or v not in ids:
                break
            arcs.append((ids[u], ids[v]))
            labels[f'b{e}'], labels[f'z{e}'] = b, z
        if len(arcs) != len(pairs):
            continue
        n = len(vertices)
        if oriented and (len(set(map(frozenset, arcs))) != len(arcs)
                         or any(sum(i in edge for edge in arcs) > 3 for i in range(n))):
            continue
        order = list(range(n))
        if oriented:
            order = two_thirds(order, arcs)
        elif 2 * sum(u < v for u, v in arcs) < len(arcs):
            order.reverse()
        result = construct({'n': n, 'arcs': arcs, 'order': order})
        if set(result['taxa']) != labels.keys() or triplets(result, labels) != requests:
            continue
        g = result['network']
        g['leaf_labels'] = {k: labels[x] for k, x in g['leaf_labels'].items()}
        result['taxa'] = sorted(taxa)
        result['triplets'] = [{'cherry': sorted(xy), 'outgroup': z} for xy, z in requests]
        return result
    raise ValueError("outside the reduction image")


def two_thirds(vertices, arcs):
    """Eliminate degree-three vertices, then sources, sinks and directed cycles."""
    left, right = [], []
    vertices = set(vertices)
    while vertices:
        indeg = {x: 0 for x in vertices}
        outdeg = indeg.copy()
        for u, v in arcs:
            outdeg[u] += 1
            indeg[v] += 1
        x = next((v for v in sorted(vertices) if indeg[v] + outdeg[v] == 3), None)
        if x is None:
            x = next((v for v in sorted(vertices) if min(indeg[v], outdeg[v]) == 0),
                     min(vertices))
        (left if outdeg[x] >= indeg[x] else right).append(x)
        vertices.remove(x)
        arcs = [edge for edge in arcs if x not in edge]
    return left + right[::-1]


def run():
    rng = Random(203)
    assert recover(set())['network'] is None
    for m in range(1, 5):
        for edges in combinations_with_replacement(permutations(range(3), 2), m):
            source = construct({'n': 4, 'arcs': list(edges)})
            labels = rng.sample(range(1000), len(source['taxa']))
            requests = triplets(source, dict(zip(source['taxa'], labels)))
            oriented = len(set(map(frozenset, edges))) == m
            for mode in ([False, True] if oriented else [False]):
                result = recover(requests, oriented=mode)
                g = result['network']
                arcs = {v: set() for v in range(g['node_count'])}
                for u, v in g['arcs']:
                    arcs[u].add(v)
                leaves = {v: int(k) for k, v in g['leaf_labels'].items()}
                shown = {atom(*t) for t in displayed(arcs, leaves)}
                score = len(shown & requests)
                assert score == result['summary']['predicted_canonical_score']
                assert 2 * score >= 17 * m
                if mode:
                    assert 3 * score >= 26 * m
            try:
                recover(requests - {next(iter(requests))})
            except ValueError:
                pass
            else:
                raise AssertionError("incomplete block accepted")
    for n in range(2, 14):
        for _ in range(125):
            vertices = list(range(n))
            rng.shuffle(vertices)
            arcs = [(x, y) for x, y in zip(vertices, vertices[1:] + vertices[:1]) if n > 2]
            rng.shuffle(vertices)
            for u, v in zip(vertices[::2], vertices[1::2]):
                if (u, v) not in arcs and (v, u) not in arcs:
                    arcs.append((u, v))
            arcs = [(u, v) if rng.randrange(2) else (v, u) for u, v in arcs]
            order = two_thirds(vertices, arcs)
            assert 3 * sum(order.index(u) < order.index(v) for u, v in arcs) >= 2 * len(arcs)
    print("PASS recovery, independent switching scores and bounded-degree orders")


if __name__ == '__main__':
    run()
