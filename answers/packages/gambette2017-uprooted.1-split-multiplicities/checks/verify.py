"""Independent literal-edge checks for the split-multiplicity theorem."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from network import (adjacency, canonical_from_support, components, contract,
                     cut_split, edge, recognize, split_multiset, validate)


def partitions(items):
    if not items:
        yield ()
        return
    a, *rest = items
    for p in partitions(rest):
        yield ((a,),) + p
        for i in range(len(p)):
            yield p[:i] + ((a,) + p[i],) + p[i+1:]


@lru_cache(None)
def rooted(items):
    if len(items) == 1:
        return (items[0],)
    result = []
    for p in partitions(list(items)):
        if len(p) >= 2:
            for children in product(*(rooted(tuple(b)) for b in p)):
                result.append(tuple(children))
    return tuple(result)


def graph(n, tree):
    fresh = n
    edges = set()
    def visit(t):
        nonlocal fresh
        if isinstance(t, int):
            return t
        u = fresh
        fresh += 1
        for child in t:
            edges.add(edge(u, visit(child)))
        return u
    edges.add(edge(0, visit(tree)))
    return frozenset(edges)


def expansions(n, tree_edges):
    adj = adjacency(tree_edges)
    large = sorted(u for u in adj if len(adj[u]) >= 4)
    choices = []
    for u in large:
        ns = sorted(adj[u])
        orders = [None]
        for p in permutations(ns[1:]):
            if p[0] < p[-1]:
                orders.append((ns[0],) + p)
        choices.append(orders)
    for selected in product(*choices):
        fresh = max(adj) + 1
        ports, out = {}, set()
        for u, order in zip(large, selected):
            if order is None:
                continue
            ports[u] = {}
            vs = []
            for v in order:
                ports[u][v] = fresh
                vs.append(fresh)
                fresh += 1
            out.update(edge(a, b) for a, b in zip(vs, vs[1:] + vs[:1]))
        for u, v in tree_edges:
            out.add(edge(ports[u][v] if u in ports else u,
                         ports[v][u] if v in ports else v))
        yield frozenset(out)


def subsets(items):
    xs = sorted(items)
    for bits in range(1 << len(xs)):
        yield {x for i, x in enumerate(xs) if bits & (1 << i)}


def all_bonds(n, edges):
    """Exhaust all edge subsets: no cactus/block theorem is used."""
    adj = adjacency(edges)
    found, answer = [], Counter()
    for k in range(1, len(edges) + 1):
        for fs in combinations(sorted(edges), k):
            f = frozenset(fs)
            if any(b <= f for b in found):
                continue
            cc = components(adj, f)
            if len(cc) > 1:
                found.append(f)
                s = cut_split(n, adj, f)
                assert s is not None
                answer[s] += 1
    return answer


def cycle_star(q):
    """q four-cycles joined to one nonbinary tree vertex, q>=3."""
    n = 3*q
    center = n
    out = set()
    for j in range(q):
        vs = [n+1+4*j+i for i in range(4)]
        out.update(edge(vs[i], vs[(i+1)%4]) for i in range(4))
        out.add(edge(center, vs[0]))
        out.update(edge(3*j+i, vs[i+1]) for i in range(3))
    return n, frozenset(out)


counts = Counter()


def check(n, template, exhaustive_bonds=False):
    _, adj, _, optional = validate(n, template, canonical=True)
    baseline = split_multiset(n, template)
    if exhaustive_bonds:
        assert baseline == all_bonds(n, template)
        counts['full_edge_subset_profiles'] += 1
    canonical = canonical_from_support(n, baseline)
    assert split_multiset(n, canonical) == baseline
    labels = {e: cut_split(n, adj, [e]) for e in optional}
    assert len(set(labels.values())) == len(optional)
    assert all(baseline[s] >= 2 for s in labels.values())
    observed = set()
    for chosen in subsets(optional):
        contracted = contract(template, chosen)
        validate(n, contracted)
        expected = baseline.copy()
        for e in chosen:
            expected[labels[e]] -= 1
        actual = split_multiset(n, contracted)
        assert actual == expected
        assert set(actual) == set(baseline)
        result = recognize(n, actual)
        assert split_multiset(n, result['edges']) == actual
        assert len(result['contracted_bridges']) == len(chosen)
        observed.add(tuple(sorted(actual.items())))
        counts['contractions_and_reconstructions'] += 1
    assert len(observed) == 2**len(optional)
    for s in baseline:
        bad = baseline.copy()
        bad[s] += 1
        try:
            recognize(n, bad)
        except ValueError:
            counts['rejected_perturbations'] += 1
        else:
            raise AssertionError('accepted excessive multiplicity')
    counts['canonical_templates'] += 1


if __name__ == '__main__':
    for n in range(3, 7):
        for t in rooted(tuple(range(1, n))):
            for g in expansions(n, graph(n, t)):
                check(n, g, exhaustive_bonds=n <= 4)
    for q in range(3, 7):
        n, g = cycle_star(q)
        check(n, g)
    print(json.dumps(dict(sorted(counts.items())), indent=2))
