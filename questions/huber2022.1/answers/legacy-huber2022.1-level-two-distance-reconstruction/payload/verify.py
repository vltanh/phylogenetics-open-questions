"""Independent graph oracles, a finite exhaustive census, and seeded tests."""
import itertools
import random
from collections import Counter

import networkx as nx
from reconstruct import reconstruct, rooted_splits


def charts(ports):
    """One representative per labelled cycle/theta/ordinary-junction symmetry."""
    ports = tuple(sorted(ports))
    n = len(ports)
    if n == 3:
        yield ("junction", ())
    for seq in itertools.permutations(ports):
        if seq[0] == min(ports) and seq[1] < seq[-1]:
            yield ("cycle", seq)
        for i in range(n+1):
            for j in range(i,n+1):
                sides = (seq[:i], seq[i:j], seq[j:])
                if sum(not s for s in sides) > 1 or tuple(sorted(sides)) != sides:
                    continue
                if sides <= tuple(sorted(s[::-1] for s in sides)):
                    yield ("theta", sides)


def install(G, node, ports, chart):
    kind, order = chart
    if kind == "junction":
        return {b:(node, "junction") for b in ports}
    at = {b:(node, "port", b) for b in ports}
    if kind == "cycle":
        nx.add_cycle(G, [at[b] for b in order])
    else:
        for s in order:
            nx.add_path(G, [(node,"pole1"), *(at[b] for b in s), (node,"pole2")])
    return at


def literal(skeleton, assignments, n):
    G = nx.Graph()
    ports = {u:install(G, u, tuple(skeleton[u]), c) for u,c in assignments.items()}
    for u,v in skeleton.edges:
        G.add_edge(ports[u][v] if u in ports else u, ports[v][u] if v in ports else v)
    for i in range(n):
        G.nodes[i]["taxon"] = i
    return G


def oracle(G,n):
    lo = [[0]*n for _ in range(n)]
    hi = [[0]*n for _ in range(n)]
    for x,y in itertools.combinations(range(n),2):
        lengths = [len(p)-1 for p in nx.all_simple_paths(G,x,y)]
        lo[x][y] = lo[y][x] = min(lengths)
        hi[x][y] = hi[y][x] = max(lengths)
    return lo,hi


def bridge_sets(G,n):
    splits = set()
    for u,v in list(nx.bridges(G)):
        G.remove_edge(u,v)
        A = frozenset(x for x in nx.node_connected_component(G,u) if isinstance(x,int))
        G.add_edge(u,v)
        if 0 in A:
            A = frozenset(range(n))-A
        if len(A) >= 2:
            splits.add(A)
    return splits


def check(G,n):
    for i in range(n):
        G.nodes[i]["taxon"] = i
    matrices = oracle(G,n)
    got = nx.Graph(reconstruct(*matrices, verify=True))
    for i in range(n):
        got.nodes[i]["taxon"] = i
    match = nx.algorithms.isomorphism.categorical_node_match("taxon",None)
    assert nx.is_isomorphic(G,got,node_match=match), (n,G.edges,got.edges)
    assert set(rooted_splits(matrices[0])) == bridge_sets(G,n)
    assert len(G) <= 6*n-10
    return len(G)


def test():
    counts = Counter()
    check(nx.path_graph(2),2)
    for n in range(3,7):
        U = nx.star_graph(n)
        U = nx.relabel_nodes(U,{i:(n if i == 0 else i-1) for i in U})
        for c in charts(range(n)):
            check(literal(U,{n:c},n),n)
            counts[f"one block/junction n={n}"] += 1
    for a,b in ((1,2),(1,3),(2,3)):
        other, = {1,2,3}-{a,b}
        S = nx.Graph([(4,0),(4,other),(4,5),(5,a),(5,b)])
        for c,d in itertools.product(charts(S[4]),charts(S[5])):
            check(literal(S,{4:c,5:d},4),4)
            counts["two blocks/junctions n=4"] += 1
    rng = random.Random(296)
    def random_chart(neighbors):
        ns = list(neighbors)
        rng.shuffle(ns)
        k = len(ns)
        if k == 3 and rng.randrange(3)==0:
            return "junction", ()
        if rng.randrange(3)==0:
            return "cycle",tuple(ns)
        while True:
            i,j = sorted([rng.randrange(k+1),rng.randrange(k+1)])
            sides = ns[:i],ns[i:j],ns[j:]
            if sum(not s for s in sides) <= 1:
                return "theta", sides
    for trial in range(120):
        n = rng.randint(5,13)
        S = nx.Graph([(0,n)])
        next_node = n+1
        todo = [(n,list(range(1,n)))]
        while todo:
            u,labels = todo.pop()
            rng.shuffle(labels)
            k = rng.randint(2,min(5,len(labels)))
            cuts = [0,*sorted(rng.sample(range(1,len(labels)),k-1)),len(labels)]
            for i,j in zip(cuts,cuts[1:]):
                if i+1 == j:
                    S.add_edge(u,labels[i])
                else:
                    S.add_edge(u,next_node)
                    todo.append((next_node,labels[i:j]))
                    next_node += 1
        c = {u:random_chart(list(S[u])) for u in S if u>=n}
        check(literal(S,c,n),n)
        counts["seeded multiple blocks n=5,...,13"] += 1
    # For three leaves the sharp order bound gives distances at most seven.
    # Compare recognition of every low<=high pair with the independent census.
    valid = set()
    U = nx.Graph([(0,3),(1,3),(2,3)])
    def key(D):
        return tuple(D[i][j] for i,j in ((0,1),(0,2),(1,2)))
    for c in charts(range(3)):
        lo,hi = oracle(literal(U,{3:c},3),3)
        valid.add((key(lo),key(hi)))
    count_valid = 0
    for entries in itertools.product([(i,j) for i in range(1,8) for j in range(i,8)],repeat=3):
        lo,hi = ([[0]*3 for _ in range(3)] for _ in range(2))
        for (x,y),(i,j) in zip(((0,1),(0,2),(1,2)),entries):
            lo[x][y] = lo[y][x] = i
            hi[x][y] = hi[y][x] = j
        try:
            reconstruct(lo,hi)
            accepted = True
        except ValueError:
            accepted = False
        assert accepted == ((key(lo),key(hi)) in valid)
        count_valid += accepted
    assert count_valid == len(valid) == 6
    print("All 21952 three-taxon matrix pairs tested; exactly six accepted.")
    print(dict(counts))
    print("All literal shortest/longest matrices, graph isomorphisms, cuts and size bounds passed.")

if __name__ == "__main__":
    test()
