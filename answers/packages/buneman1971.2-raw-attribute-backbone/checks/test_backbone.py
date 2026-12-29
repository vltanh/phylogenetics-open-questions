"""Compare every reported status with exhaustive graphs and fully resolved trees."""
from itertools import combinations
from random import Random
from backbone import optimal_family, raw_splits, reconstruct, realize_graph, conflict_graph, split_scores


def graphs():
    count = 0
    for m in range(6):
        pairs = list(combinations(range(m),2))
        for code in range(1 << len(pairs)):
            adj = {v:set() for v in range(m)}
            for i,(u,v) in enumerate(pairs):
                if (code >> i) & 1:
                    adj[u].add(v)
                    adj[v].add(u)
            for weights in [{v:1 for v in adj},{v:1+(v*7+code)%4 for v in adj}]:
                opt = []
                high = -1
                for t in range(1 << m):
                    s = {i for i in range(m) if (t >> i) & 1}
                    if any(adj[v] & s for v in s):
                        continue
                    value = sum(weights[v] for v in s)
                    if value > high:
                        opt = []
                        high = value
                    if value == high:
                        opt.append(s)
                ans = optimal_family(weights,adj)
                forced = set.intersection(*opt)
                possible = set.union(*opt)
                assert ans['witness'] in opt and ans['value'] == high
                assert (ans['forced'],ans['optional'],ans['absent']) == (
                       forced,possible-forced,set(adj)-possible)
                assert ans['flows'] <= 2**len(ans['modulator'])
                if m:
                    n,columns = realize_graph(weights,adj)
                    w,_ = raw_splits(columns,n)
                    ids = list(w)
                    conflicts = conflict_graph(w)
                    assert all(conflicts[ids[v]] == {ids[u] for u in neighbors}
                               for v,neighbors in adj.items())
                count += 1
    return count


def all_trees(n):
    """Generate all unrooted binary labeled trees by subdividing an edge."""
    trees = [[(0,-1),(1,-1),(2,-1)]]
    for v in range(3,n):
        children = []
        for edges in trees:
            for i,(a,b) in enumerate(edges):
                z = 1-v
                children.append(edges[:i]+edges[i+1:]+[(a,z),(b,z),(v,z)])
        trees = children
    def split_set(edges):
        adj = {}
        for u,v in edges:
            adj.setdefault(u,[]).append(v)
            adj.setdefault(v,[]).append(u)
        found = set()
        def side(v,p):
            acc = 1 << v if v >= 0 else 0
            for u in adj[v]:
                if u != p:
                    acc |= side(u,v)
            if 2 <= acc.bit_count() <= n-2:
                found.add(acc)
            return acc
        side(0,None)
        return found
    return [split_set(edges) for edges in trees]


def extracted(tree,n):
    found = set()
    def visit(node):
        if isinstance(node,int):
            return 1 << node
        x = sum(visit(ch) for ch in node)
        if 2 <= x.bit_count() <= n-2:
            found.add(x)
        return x
    visit(tree)
    return found


def raw_checks():
    rng = Random(1971)
    matrices = evaluated = 0
    for n in range(4,8):
        trees = all_trees(n)
        for case in range(80):
            m = rng.randrange(17)
            columns = [(tuple(rng.randrange(2) for _ in range(n)),rng.randrange(1,4))
                       for _ in range(m)]
            if m:
                col,w = columns[0]
                columns.append((tuple(1-b for b in col),w))
            weights,fixed = raw_splits(columns,n)
            best = max(fixed+sum(weights.get(x,0) for x in t) for t in trees)
            opts = [t for t in trees if fixed+sum(weights.get(x,0) for x in t) == best]
            forced,possible = set.intersection(*opts),set.union(*opts)
            ans = reconstruct(columns,n)
            assert best == ans['value'] and ans['forced'] == forced
            assert ans['optional'] == (set(weights)&possible)-forced
            assert ans['absent'] == set(weights)-possible
            assert ans['forced'] == extracted(ans['consensus_tree'],n)
            assert extracted(ans['example_tree'],n) == ans['witness']
            q = rng.choice(list(trees[0]))
            score_by_tree = [(t,fixed+sum(weights.get(x,0) for x in t)) for t in trees]
            assert split_scores(columns,n,q) == (
                max(s for t,s in score_by_tree if q in t),
                max(s for t,s in score_by_tree if q not in t))
            matrices += 1
            evaluated += len(trees)
    return matrices,evaluated

if __name__ == '__main__':
    print('Weighted graphs:',graphs())
    m,e = raw_checks()
    print('Raw matrices:',m,'binary tree scores:',e)
