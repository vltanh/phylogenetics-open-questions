"""Literal cactus reconstruction from split multiplicities; standard library only."""
from collections import Counter, defaultdict
from itertools import combinations
import json
import sys


def edge(u, v):
    return (u, v) if u < v else (v, u)


def adjacency(edges):
    adj = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return dict(adj)


def components(adj, removed=frozenset(), forbidden=None):
    unseen = set(adj)
    if forbidden is not None:
        unseen.discard(forbidden)
    result = []
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        reached, todo = {start}, [start]
        while todo:
            u = todo.pop()
            for v in adj[u]:
                if v in unseen and edge(u, v) not in removed:
                    unseen.remove(v)
                    reached.add(v)
                    todo.append(v)
        result.append(reached)
    return result


def blocks(edges):
    """Tarjan edge blocks, independent of the graph construction."""
    adj = adjacency(edges)
    if not adj or len(components(adj)) != 1:
        raise ValueError("graph must be connected and nonempty")
    time = 0
    entered, low, stack, result = {}, {}, [], []

    def visit(u, parent):
        nonlocal time
        entered[u] = low[u] = time
        time += 1
        for v in sorted(adj[u]):
            if v == parent:
                continue
            e = edge(u, v)
            if v not in entered:
                stack.append(e)
                visit(v, u)
                low[u] = min(low[u], low[v])
                if low[v] >= entered[u]:
                    block = []
                    while True:
                        f = stack.pop()
                        block.append(f)
                        if f == e:
                            break
                    result.append(frozenset(block))
            elif entered[v] < entered[u]:
                stack.append(e)
                low[u] = min(low[u], entered[v])
    visit(min(adj), None)
    return result


def validate(n, edges, canonical=False):
    if n < 3:
        raise ValueError("at least three taxa required")
    edges = frozenset(edge(u, v) for u, v in edges)
    if any(u == v for u, v in edges):
        raise ValueError("loops are not allowed")
    adj = adjacency(edges)
    if {v for v in adj if len(adj[v]) == 1} != set(range(n)):
        raise ValueError("the labelled taxa must be exactly the leaves")
    if any(len(adj[v]) < 3 for v in adj if v >= n):
        raise ValueError("unlabelled internal degrees must be at least three")
    cyclic, bridges = Counter(), set()
    for b in blocks(edges):
        if len(b) == 1:
            bridges.update(b)
        else:
            ba = adjacency(b)
            if len(b) < 4 or any(len(a) != 2 for a in ba.values()):
                raise ValueError("nontrivial blocks must be cycles of length >=4")
            cyclic.update(ba.keys())
    if canonical and any(c != 1 or len(adj[v]) != 3 for v, c in cyclic.items()):
        raise ValueError("canonical cycle vertices must be disjoint and trivalent")
    optional = {e for e in bridges if all(v >= n for v in e)
                and any(v in cyclic for v in e)}
    return edges, adj, bridges, optional


def normalize(n, mask):
    full = (1 << n) - 1
    if mask <= 0 or mask >= full:
        raise ValueError("a split must have two nonempty sides")
    return mask ^ full if mask & 1 else mask


def cut_split(n, adj, cut):
    cc = components(adj, frozenset(cut))
    if len(cc) != 2:
        return None
    a = sum(1 << v for v in cc[0] if v < n)
    if a == 0 or a == (1 << n) - 1:
        return None
    return normalize(n, a)


def split_multiset(n, edges):
    """Count literal minimal cuts, independently of the profile formula."""
    edges, adj, bridges, _ = validate(n, edges)
    answer = Counter()
    for e in bridges:
        answer[cut_split(n, adj, [e])] += 1
    for e, f in combinations(sorted(edges - bridges), 2):
        s = cut_split(n, adj, [e, f])
        if s is not None:
            answer[s] += 1
    return answer


def contract(edges, selected):
    parent = {u: u for u in adjacency(edges)}

    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    for u, v in selected:
        a, b = find(u), find(v)
        parent[max(a, b)] = min(a, b)
    return frozenset(edge(find(u), find(v)) for u, v in edges
                     if find(u) != find(v))


def incompatible(a, b):
    return bool(a & b and a & ~b and b & ~a)


def canonical_from_support(n, support):
    """Published incompatible-component/block-tree reconstruction.

    The emitted literal graph and its complete split support are validated.
    Taxon 0 is the anchor omitted by every normalized split mask.
    """
    support = set(support)
    full = (1 << n) - 1
    if n < 3 or any(s != normalize(n, s) for s in support):
        raise ValueError("invalid normalized split support")
    trivial = {normalize(n, 1 << i) for i in range(n)}
    if not trivial <= support:
        raise ValueError("all trivial splits are required")
    inc = {s: set() for s in support}
    for a, b in combinations(sorted(support), 2):
        if incompatible(a, b):
            inc[a].add(b)
            inc[b].add(a)
    inc_comps = components(inc)
    compatible = {next(iter(c)) for c in inc_comps if len(c) == 1}
    top = full ^ 1
    if top not in compatible:
        raise ValueError("missing anchor split")
    cluster_vertex = {}
    fresh = n
    for c in sorted(compatible, key=lambda x: (x.bit_count(), x)):
        if c.bit_count() == 1:
            cluster_vertex[c] = c.bit_length() - 1
        else:
            cluster_vertex[c] = fresh
            fresh += 1
    tree_edges = {edge(0, cluster_vertex[top])}
    for c in compatible - {top}:
        supersets = [d for d in compatible if c != d and c & d == c]
        if not supersets:
            raise ValueError("compatible splits do not form a hierarchy")
        parent = min(supersets, key=lambda x: (x.bit_count(), x))
        tree_edges.add(edge(cluster_vertex[c], cluster_vertex[parent]))
    ta = adjacency(tree_edges)
    if len(components(ta)) != 1:
        raise ValueError("invalid block tree")
    branches = {}
    for u in ta:
        if u < n:
            continue
        branch = {}
        for cc in components(ta, forbidden=u):
            ns = ta[u] & cc
            if len(ns) != 1:
                raise ValueError("invalid block-tree branch")
            mask = sum(1 << v for v in cc if v < n)
            branch[mask] = next(iter(ns))
        branches[u] = branch
    replacements, cycle_edges = {}, set()
    for comp in inc_comps:
        if len(comp) == 1:
            continue
        signatures = defaultdict(int)
        order = sorted(comp)
        for i in range(n):
            signatures[tuple(bool(s & (1 << i)) for s in order)] |= 1 << i
        atoms = sorted(signatures.values())
        if len(atoms) < 4:
            raise ValueError("nontrivial component has fewer than four ports")
        candidates = [u for u, b in branches.items() if set(b) == set(atoms)]
        if len(candidates) != 1:
            raise ValueError("incompatible component has no unique block-tree vertex")
        u = candidates[0]
        if u in replacements:
            raise ValueError("two components request the same cycle")
        ca = {a: set() for a in atoms}
        for a, b in combinations(atoms, 2):
            if normalize(n, a | b) in support:
                ca[a].add(b)
                ca[b].add(a)
        if any(len(vs) != 2 for vs in ca.values()) or len(components(ca)) != 1:
            raise ValueError("port adjacencies are not one cycle")
        port_node = {}
        for a in atoms:
            port_node[a] = fresh
            fresh += 1
        replacements[u] = {branches[u][a]: port_node[a] for a in atoms}
        for a in atoms:
            for b in ca[a]:
                cycle_edges.add(edge(port_node[a], port_node[b]))
    answer = set(cycle_edges)
    for u, v in tree_edges:
        answer.add(edge(replacements[u][v] if u in replacements else u,
                        replacements[v][u] if v in replacements else v))
    answer, _, _, _ = validate(n, answer, canonical=True)
    if set(split_multiset(n, answer)) != support:
        raise ValueError("support is not the complete split system of a cactus")
    return answer


def recover_from_canonical(n, canonical, multiplicities):
    canonical, adj, _, optional = validate(n, canonical, canonical=True)
    baseline = split_multiset(n, canonical)
    if any(not isinstance(v, int) or isinstance(v, bool) or v <= 0
           for v in multiplicities.values()):
        raise ValueError("multiplicities must be positive integers")
    if set(multiplicities) != set(baseline):
        raise ValueError("split support differs from the template")
    by_split = {cut_split(n, adj, [e]): e for e in optional}
    if len(by_split) != len(optional):
        raise ValueError("noninjective optional bridge splits")
    chosen = set()
    for s, m in baseline.items():
        deficit = m - multiplicities[s]
        if deficit == 0:
            continue
        if deficit != 1 or s not in by_split:
            raise ValueError("invalid multiplicity at split %d" % s)
        chosen.add(by_split[s])
    result = contract(canonical, chosen)
    validate(n, result)
    if split_multiset(n, result) != Counter(multiplicities):
        raise AssertionError("literal output failed independent cut verification")
    return result, chosen


def recognize(n, multiplicities):
    canonical = canonical_from_support(n, multiplicities)
    result, selected = recover_from_canonical(n, canonical, multiplicities)
    return {"n": n, "edges": sorted(result),
            "canonical_edges": sorted(canonical),
            "contracted_bridges": sorted(selected)}


if __name__ == "__main__":
    request = json.load(sys.stdin)
    try:
        n = request["n"]
        entries = request["multiplicities"]
        multiplicities = {normalize(n, int(s)): m for s, m in entries.items()}
        if len(multiplicities) != len(entries):
            raise ValueError("the same unordered split was supplied twice")
        print(json.dumps({"accepted": True, **recognize(n, multiplicities)}, indent=2))
    except (KeyError, TypeError, ValueError) as error:
        print(json.dumps({"accepted": False, "reason": str(error)}, indent=2))
        sys.exit(1)
