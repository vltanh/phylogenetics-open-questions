"""Independent checks against fully enumerated routes on labelled source graphs."""
from collections import Counter, defaultdict
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product, combinations
from math import comb
from pathlib import Path
import random
from itertools import chain, repeat

import networkx as nx
from reconstruction import level_one, from_histograms, from_summaries, forward_polynomials, from_occurrences, rank_value, count_quotient, counts_from_quotient

q296 = Path(__file__).resolve().parents[1]/"huber2022.1-level-two-distance-reconstruction"/"verify.py"
spec = spec_from_file_location("q296_examples",q296)
examples = module_from_spec(spec)
spec.loader.exec_module(examples)


def insert_run(G,a,b,t):
    """Build source diamonds with NetworkX. New ports are the nonadjacent pair."""
    G.remove_edge(a,b)
    node = ("source diamonds", a,b)
    prev = a
    for k in range(t):
        sub = nx.complete_graph(4)
        sub.remove_edge(0,3)
        names = {j:(node,k,j) for j in sub}
        G.update(nx.relabel_nodes(sub,names))
        G.add_edge(prev,names[0])
        prev = names[3]
    G.add_edge(prev,b)


def histograms(G,n):
    H = [[None]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        H[i][j] = dict(Counter(len(p)-1 for p in nx.all_simple_paths(G,i,j)))
    return H


def iso(A,B,n):
    A,B = nx.Graph(A),nx.Graph(B)
    for i in range(n):
        A.nodes[i]["label"] = B.nodes[i]["label"] = i
    eq = nx.algorithms.isomorphism.categorical_node_match("label",None)
    return nx.is_isomorphic(A,B,node_match=eq)


def structural_quotient(G,n):
    """Extract the decorated tree directly from graph bridges and theta poles."""
    core = G.copy()
    bridges = list(nx.bridges(core))
    core.remove_edges_from(bridges)
    parts = list(nx.connected_components(core))
    owner = {v:k for k,S in enumerate(parts) for v in S}
    rank = {k:core.subgraph(S).number_of_edges()-len(S)+1 for k,S in enumerate(parts)}
    tree = nx.Graph()
    tree.add_nodes_from(rank)
    port = {}
    for a,b in bridges:
        i,j = owner[a],owner[b]
        tree.add_edge(i,j)
        port[i,j],port[j,i] = a,b
    endpoints = {i for i in tree if rank[i] != 2 or tree.degree(i) != 2}
    runs = []
    for i in endpoints:
        for j in tree[i]:
            a,b = i,j
            t = 0
            while b not in endpoints:
                t += 1
                a,b = b,next(k for k in tree[b] if k!=a)
            if i<b:
                runs.append((i,b,t,port[i,j],port[b,a]))
    sets = nx.utils.UnionFind(endpoints)
    for i,j,t,_,_ in runs:
        if rank[i]+rank[j]+4*t == 0:
            sets.union(i,j)
    T = nx.Graph()
    T.add_nodes_from(sets[i] for i in endpoints)
    for i,j,t,a,b in runs:
        u,v = sets[i],sets[j]
        if u!=v:
            T.add_edge(u,v,t=t,ports={u:a,v:b})
    root = sets[owner[0]]
    parent = {root:None}
    for a,b in nx.bfs_edges(T,root):
        parent[b] = a
    classes = {u:{i for i in range(n) if sets[owner[i]]==u} for u in T}
    for u in reversed(list(parent)):
        p = parent[u]
        if p is not None:
            classes[p].update(classes[u])
    result = {}
    for u in T:
        k = rank[u]
        t = 0 if parent[u] is None else T[u][parent[u]]["t"]
        sides = defaultdict(set)
        if k==2:
            local = core.subgraph(parts[u]).copy()
            local.remove_nodes_from([v for v in local if local.degree(v)==3])
            side = {v:j for j,Z in enumerate(nx.connected_components(local)) for v in Z}
            for v in T[u]:
                reference = None if v==parent[u] else frozenset(classes[v])
                sides[side[T[u][v]["ports"][u]]].add(reference)
        result[frozenset(classes[u])] = k,t,frozenset(frozenset(z) for z in sides.values())
    return result


def check(G,n,runs=0,one=False):
    H = histograms(G,n)
    totals = [[1 if i==j else sum(H[min(i,j)][max(i,j)].values()) for j in range(n)] for i in range(n)]
    quotient = count_quotient(totals)
    assert counts_from_quotient(quotient) == totals
    assert quotient == structural_quotient(G,n)
    result = from_histograms(H,check=True)
    assert sum(t for _,_,t in result.runs) == runs
    assert iso(result.expand(),G,n)
    if one:
        shortest = [[0 if i==j else min(H[min(i,j)][max(i,j)]) for i in range(n)] for j in range(n)]
        assert iso(level_one(shortest),G,n)


def exhaustive_level_one():
    # A rooted encoding of all non-plane trees on labelled leaves: each
    # internal node partitions its descendant set into >=2 child blocks.
    def partitions(labels):
        groups = []
        def rec(i):
            if i==len(labels):
                if len(groups)>=2:
                    yield tuple(tuple(g) for g in groups)
                return
            x = labels[i]
            for g in groups:
                g.append(x)
                yield from rec(i+1)
                g.pop()
            groups.append([x])
            yield from rec(i+1)
            groups.pop()
        yield from rec(0)
    def rooted(labels):
        if len(labels)==1:
            yield labels[0]
        else:
            for parts in partitions(labels):
                yield from product(*(rooted(a) for a in parts))
    counts = []
    for n in range(3,6):
        count = 0
        for shape in rooted(tuple(range(1,n))):
            S = nx.Graph()
            def add(t,parent):
                if isinstance(t,int):
                    S.add_edge(parent,t)
                else:
                    k = n+S.number_of_nodes()
                    S.add_edge(parent,k)
                    for child in t:
                        add(child,k)
            add(shape,0)
            internal = [u for u in S if u>=n]
            for cs in product(*([c for c in examples.charts(S[u]) if c[0]!="theta"] for u in internal)):
                G = examples.literal(S,dict(zip(internal,cs)),n)
                d = [[nx.shortest_path_length(G,i,j) for j in range(n)] for i in range(n)]
                assert iso(level_one(d),G,n)
                count += 1
        counts.append(count)
    assert counts == [2,15,192], counts
    print("All 209 labelled level-at-most-one networks on three to five taxa passed.")


def test():
    exhaustive_level_one()
    check(nx.empty_graph(1),1,one=True)
    rng = random.Random(295)
    total = 0
    for n in range(3,6):
        U = nx.star_graph(n)
        U = nx.relabel_nodes(U,{i:(n if i==0 else i-1) for i in U})
        for c in examples.charts(range(n)):
            G = examples.literal(U,{n:c},n)
            check(G,n,one=(c[0]!="theta"))
            total += 1
        if n == 3:
            for c in examples.charts(range(n)):
                for assignment in product(range(3),repeat=3):
                    if sum(assignment)>3:
                        continue
                    G = examples.literal(U,{n:c},n)
                    for i,t in enumerate(assignment):
                        if t:
                            b, = G[i]
                            insert_run(G,i,b,t)
                    check(G,n,sum(assignment))
                    total += 1
    for a,b in ((1,2),(1,3),(2,3)):
        other, = {1,2,3}-{a,b}
        S = nx.Graph([(4,0),(4,other),(4,5),(5,a),(5,b)])
        for c,d in product(examples.charts(S[4]),examples.charts(S[5])):
            G = examples.literal(S,{4:c,5:d},4)
            es = list(nx.bridges(G))
            e,f = rng.sample(es,2)
            insert_run(G,*e,1)
            insert_run(G,*f,1)
            check(G,4,2)
            total += 1
    for _ in range(90):
        n = rng.randrange(4,10)
        S = nx.Graph([(0,n)])
        next_id = n+1
        jobs = [(n,list(range(1,n)))]
        while jobs:
            p,leaves = jobs.pop()
            rng.shuffle(leaves)
            cuts = sorted(rng.sample(range(1,len(leaves)),rng.randint(1,min(3,len(leaves)-1))))
            for i,j in zip([0]+cuts,cuts+[len(leaves)]):
                if j-i == 1:
                    S.add_edge(p,leaves[i])
                else:
                    S.add_edge(p,next_id)
                    jobs.append((next_id,leaves[i:j]))
                    next_id += 1
        choices = {u:rng.choice(list(examples.charts(S[u]))) for u in S if u>=n}
        G = examples.literal(S,choices,n)
        if all(c[0]!="theta" for c in choices.values()):
            check(G,n,one=True)
        es = list(nx.bridges(G))
        k = rng.randrange(4)
        for e in rng.sample(es,k):
            insert_run(G,*e,1)
        check(G,n,k)
        total += 1
    for t in (0,1,2,7,64):
        h = {3*t+1+k:2**t*comb(t,k) for k in range(t+1)}
        H = [[None,h],[None,None]]
        result = from_histograms(H,check=True)
        assert sum(r for _,_,r in result.runs) == t
        assert len(result.expand()) == 4*t+2
    two = [[None,chain(repeat(7,4),repeat(8,8),repeat(9,4))],[None,None]]
    assert from_occurrences(two,check=True).runs[0][2] == 2
    t = 10**200+1
    mat = lambda x:[[0,x],[x,0]]
    result = from_summaries(mat(3*t+1),mat(4*t+1),mat(2*t))
    assert len(result.core)==2 and result.runs[0][2]==t
    modified = [[None,{7:5,8:7,9:4}],[None,None]]
    assert from_histograms(modified).runs[0][2] == 2
    try:
        from_histograms(modified,check=True)
    except ValueError:
        pass
    else:
        raise AssertionError("unchanged extrema and counts must not mask incorrect coefficient weights")
    print(f"{total} exhaustive/seeded graph instances, singleton, serial binomial histograms, 201-digit run, and coefficient rejection passed.")

if __name__ == "__main__":
    test()
