"""Independent edge-direction oracle and exhaustive bounded-order checks."""
from collections import Counter
from itertools import combinations, permutations, product
from orient import adjacency, fixed_root, minimum_stacks


def connected(adj):
    queue, found = [next(iter(adj))], set()
    while queue:
        v = queue.pop()
        if v not in found:
            found.add(v)
            queue.extend(adj[v] - found)
    return len(found) == len(adj)


def labelled_graphs(degrees, i=0, edges=()):
    """Construct each graph of the fixed degree sequence once by its forward neighbours."""
    if i == len(degrees):
        yield edges
        return
    candidates = [j for j in range(i+1,len(degrees)) if degrees[j] > 0]
    for chosen in combinations(candidates,degrees[i]):
        updated = list(degrees)
        for j in chosen:
            updated[j] -= 1
        if any(updated[j] > len(degrees)-i-2 for j in range(i+1,len(degrees))):
            continue
        yield from labelled_graphs(updated, i+1, edges+tuple((i,j) for j in chosen))


def small_graphs():
    for n in (2,4,6,8):
        verts = range(n)
        for leaves in range(1,n+1):
            degree = [1]*leaves + [3]*(n-leaves)
            seen = set()
            # Labels may be chosen with leaves first because the problem ignores their names.
            for edges in labelled_graphs(degree):
                adj = adjacency(edges)
                if [len(adj.get(v,())) for v in verts] != degree or not connected(adj):
                    continue
                if edges in seen:
                    continue
                codes = (tuple(sorted(tuple(sorted((p[u],p[v]))) for u,v in edges))
                           for a in permutations(range(leaves))
                           for b in permutations(range(leaves,n)) for p in (a+b,))
                seen.update(codes)
                yield edges


def split_graph(edges, edge):
    root = max(v for e in edges for v in e) + 1
    return adjacency([e for e in edges if e != edge]+[(u,root) for u in edge]),root


def inspect(adj, root, arcs):
    """Check graph, degrees, acyclicity and return stack count and retic-parent leaves."""
    if len(arcs)*2 != sum(map(len,adj.values())) or any(
            v not in adj[u] or (v,u) in arcs for u,v in arcs):
        return None
    indeg = Counter(v for _,v in arcs)
    for v in adj:
        allowed = (0,) if v == root else (1,) if len(adj[v]) == 1 else (1,2)
        if indeg[v] not in allowed:
            return None
    d = indeg.copy()
    q = [root]
    processed = 0
    while q:
        v = q.pop()
        processed += 1
        for w in adj[v]:
            if (v,w) in arcs:
                d[w] -= 1
                if d[w] == 0:
                    q.append(w)
    if processed != len(adj):
        return None
    return (sum(indeg[u] == indeg[v] == 2 for u,v in arcs),
            sum(indeg[u] == 2 and len(adj[v]) == 1 for u,v in arcs))


def oracle(adj,root,stats,check_cuts):
    edges = [(u,v) for u in adj for v in adj[u] if u < v]
    domain = [[(a,b) for a,b in ((u,v),(v,u)) if a == root or (b != root and len(adj[a]) != 1)]
              for u,v in edges]
    leaves = sum(len(ns)==1 for ns in adj.values())
    best = None
    for arcs in product(*domain):
        arcs = frozenset(arcs)
        answer = inspect(adj,root,arcs)
        if answer is None:
            continue
        s,q = answer
        stats['orientations'] += 1
        if check_cuts:
            for size in range(len(adj)+1):
                for prefix in combinations(adj,size):
                    prefix = set(prefix)
                    if any(a not in prefix and b in prefix for a,b in arcs):
                        continue
                    cut = sum(a in prefix and b not in prefix for a,b in arcs)
                    assert cut <= leaves+q+s
                    stats['ideals'] += 1
        best = s if best is None else min(best,s)
    return best


def layers(t):
    """Two-leaf, level-2t strip, after suppressing its root."""
    edges = [(0,1)]
    for j in range(t):
        i = 4*j
        edges.extend((i+a,i+b) for a in (0,1) for b in (2,3))
        edges.extend([(i+2,i+4),(i+3,i+5)])
    return tuple(edges)


def check_graph(edges,stats,check_cuts):
    values = []
    for edge in edges:
        adj,root = split_graph(edges,edge)
        expected = oracle(adj,root,stats,check_cuts)
        actual = fixed_root(adj,root)
        assert (actual and actual[0]) == expected
        if actual is not None:
            assert inspect(adj,root,actual[1])[0] == expected
            values.append(expected)
        stats['root_edges'] += 1
        stats['infeasible_fixed'] += expected is None
        stats['positive_fixed'] += expected is not None and expected > 0
    result = minimum_stacks(edges)
    expected = min(values,default=None)
    assert (result and result[0]) == expected
    stats['positive_min'] += expected is not None and expected > 0
    stats['infeasible_graphs'] += expected is None
    stats['graphs'] += 1


if __name__ == '__main__':
    stats = Counter()
    for edges in small_graphs():
        check_graph(edges,stats,True)
    print('All unlabelled connected simple binary inputs with 2..8 vertices and at least one leaf:',dict(stats))
    # Internal core forms a K4 whose two distinct edges carry a subdivision with a leaf.
    vals = Counter()
    for edge2 in ((1,2),(2,3)):
        core = set(combinations(range(4),2))-{(0,1),edge2}
        es = tuple(core | {(0,4),(1,4),(4,6),(edge2[0],5),(edge2[1],5),(5,7)})
        check_graph(es,vals,False)
    # A leafless K4 pendant forces its unique bridge to point toward the leaves.
    # Either of two such pendants would have to contain the root. No root is possible.
    def pendant(i):
        return {(u+i,v+i) for u,v in combinations(range(4),2) if (u,v)!=(0,1)} | {(i,i+4),(i+1,i+4)}
    impossible = tuple(pendant(0) | pendant(5) | {(4,10),(9,11),(10,11),(10,12),(11,13)})
    assert minimum_stacks(impossible) is None
    print('Two subdivided K4 cases:',dict(vals),'; leafless-pendant obstruction verified')
    for t in range(1,7):
        edges = layers(t)
        adj,root = split_graph(edges,(0,1))
        answer = fixed_root(adj,root)
        assert answer[0] == 0 and inspect(adj,root,answer[1]) == (0,2)
    print('Two-leaf strips with 1..6 layers: all orientation certificates validated')
