"""Synthetic vertex-cover, preorder and independent leaf-cluster checks."""

from itertools import combinations, product
from random import Random

from solve import Instance, Network, add_ambiguous_pairs, close, pair, quotient_network, solve, support


def subsets(values):
    values = tuple(values)
    for k in range(len(values) + 1):
        yield from combinations(values, k)


def actual_lcas(network):
    """Compute descendant sets and LCA sets by independent path traversal."""
    def reachable(start):
        seen = set()
        todo = list(network.children[start])
        while todo:
            node = todo.pop()
            if node not in seen:
                seen.add(node)
                todo.extend(network.children[node])
        assert start not in seen
        return seen

    below = [reachable(v) for v in range(len(network.children))]
    all_children = set().union(*network.children)
    assert len(set(range(len(below))) - all_children) == 1
    assert {v for v, children in enumerate(network.children) if not children} ==         set(network.leaves.values())
    assert all(len(children) != 1 for children in network.children)

    lcas = {}
    for x, y in combinations(network.leaves, 2):
        a, b = network.leaves[x], network.leaves[y]
        common = {v for v, row in enumerate(below) if a in row and b in row}
        minimal = {v for v in common if below[v].isdisjoint(common)}
        assert minimal
        lcas[pair(x, y)] = minimal
    return lcas, below


def displayed(triple, anchored, lcas, below):
    relevant = [lcas[p] for p in support(triple, anchored)]
    if any(len(ancestors) != 1 for ancestors in relevant):
        return False
    lower, upper, *second = (next(iter(ancestors)) for ancestors in relevant)
    return lower in below[upper] and (not second or second[0] == upper)


def validate(instance, network, expected_missing):
    lcas, below = actual_lcas(network)
    assert {p for p, ancestors in lcas.items() if len(ancestors) != 1} == expected_missing
    assert all(displayed(triple, instance.anchored, lcas, below) for triple in instance.required)
    assert not any(displayed(triple, instance.anchored, lcas, below) for triple in instance.forbidden)


def reduction(n, edges, anchored):
    x, b = "x", "b"
    leaves = (x, b) + tuple(f"{name}{i}" for i in range(n) for name in "vzcd")
    required = []
    forbidden = []
    for i in range(n):
        v, z, c, d = (f"{name}{i}" for name in "vzcd")
        required.extend(((x, b, z), (v, c, z), (b, c, z), (v, d, b), (z, d, b)))
        if i + 1 < n:
            required.append((x, z, f"z{i+1}"))
        forbidden.append((x, v, z))
    for i, j in edges:
        v_i, z_i, v_j = f"v{i}", f"z{i}", f"v{j}"
        required.extend(((v_i, z_i, v_j), (z_i, b, v_j)))
        forbidden.append((x, v_i, v_j))
    if anchored:
        required += [(y, x, z) for x, y, z in required]
    return Instance(leaves, tuple(required), tuple(forbidden), anchored)


def spine(instance, n, cover):
    network = Network([], {})
    for x in instance.leaves:
        network.leaves[x] = network.add(())
    ix = network.leaves
    old = network.add((ix["x"], ix["b"]))
    for i in range(n):
        v, z, c, d = (ix[f"{name}{i}"] for name in "vzcd")
        network.children[old].add(c)
        left = network.add((v, c, d))
        right = network.add((z, d))
        old = network.add((old, left, right))
    add_ambiguous_pairs(network, (pair("x", f"v{i}") for i in cover))
    return network


def graph_checks():
    patterns, instances = 0, 0
    for n in range(1, 5):
        for edges in subsets(combinations(range(n), 2)):
            for anchored in (False, True):
                instance = reduction(n, edges, anchored)
                assert instance.optional == {pair("x", f"v{i}") for i in range(n)}
                minimum = n + 1
                baseline = spine(instance, n, ())
                assert all(len(ls) == 1 for ls in actual_lcas(baseline)[0].values())
                for cover in subsets(range(n)):
                    missing = {pair("x", f"v{i}") for i in cover}
                    predicted = all(i in cover or j in cover for i, j in edges)
                    result = close(instance, set(instance.pairs) - missing)
                    assert (result is not None) == predicted
                    if predicted:
                        minimum = min(minimum, len(cover))
                        validate(instance, spine(instance, n, cover), missing)
                        validate(instance, quotient_network(instance, result, missing), missing)
                    patterns += 1
                missing, network = solve(instance)
                assert len(missing) == minimum
                validate(instance, network, missing)
                instances += 1
    return patterns, instances


def catalogue_of_cluster_models(leaves, anchored):
    """Enumerate active pair clusters directly, without using the preorder rules."""
    pairs = tuple(pair(x, y) for x, y in combinations(leaves, 2))
    triples = [(x, y, z) for p in pairs for x in p for y in p - {x} for z in leaves if z not in p]
    choices = [(None,) + tuple(p | set(extra) for extra in subsets(set(leaves) - p)) for p in pairs]
    signatures = {}
    for clusters in product(*choices):
        assignment = {p: c for p, c in zip(pairs, clusters) if c is not None}
        if any(p <= other and not cluster <= other
               for p, cluster in assignment.items() for other in assignment.values()):
            continue
        signature = set()
        for triple in triples:
            relevant = support(triple, anchored)
            if not all(p in assignment for p in relevant):
                continue
            lower, upper, *other = (assignment[p] for p in relevant)
            if lower < upper and (not other or other[0] == upper):
                signature.add(triple)
        frozen = frozenset(signature)
        signatures[frozen] = max(signatures.get(frozen, -1), len(assignment))
    return triples, signatures


def independent_checks():
    counts = []
    rng = Random(20261204)
    for n in (3, 4):
        leaves = tuple("abcd"[:n])
        for anchored in (False, True):
            triples, models = catalogue_of_cluster_models(leaves, anchored)
            for _ in range(170):
                rng.shuffle(triples)
                n_required = rng.randrange(len(triples) + 1)
                n_forbidden = rng.randrange(len(triples) - n_required + 1)
                required = tuple(triples[:n_required])
                forbidden = tuple(triples[n_required:n_required + n_forbidden])
                instance = Instance(leaves, required, forbidden, anchored)
                expected = max((count for signature, count in models.items()
                                if set(required) <= signature and set(forbidden).isdisjoint(signature)),
                               default=-1)
                result = solve(instance)
                if expected == -1:
                    assert result is None
                else:
                    assert result is not None
                    missing, network = result
                    assert len(instance.pairs) - len(missing) == expected
                    validate(instance, network, missing)
            counts.append(len(models))
    return counts


if __name__ == "__main__":
    patterns, instances = graph_checks()
    signatures = independent_checks()
    print(f"{patterns} cover patterns across {instances} graph/orientation instances")
    print(f"680 comparisons against independent leaf-cluster tests with {signatures} display signature counts")
