from collections import defaultdict
from itertools import combinations, product
from random import Random
from witness import scaffold, witness

def verify_decomposition(vertices, edges, bags, links, width):
    adj = [set() for _ in bags]
    for a, b in links:
        adj[a].add(b)
        adj[b].add(a)
    def component(indices):
        found = {next(iter(indices))}
        todo = list(found)
        while todo:
            for i in (adj[todo.pop()] & indices) - found:
                found.add(i)
                todo.append(i)
        return found
    assert len(links) == len(bags)-1 and len(component(set(range(len(bags))))) == len(bags)
    assert max(map(len,bags)) <= width+1 and set.union(*bags) == vertices
    covered = {frozenset(edge) for bag in bags for edge in combinations(bag, 2)}
    assert all(frozenset(edge) in covered for edge in edges)
    for x in vertices:
        at = {i for i,b in enumerate(bags) if x in b}
        assert component(at) == at

def profile(tree):
    result = set()
    def visit(node):
        if isinstance(node, int):
            return {node}, []
        a, left = visit(node[0])
        b, right = visit(node[1])
        return a|b, left + right + [a,b]
    labels, clades = visit(tree)
    for clade in clades:
        for a,b in combinations(sorted(clade), 2):
            result.update((a,b,c) for c in labels-clade)
    return result

def trees(labels):
    if len(labels) == 1:
        yield min(labels)
        return
    for size in range(1,len(labels)):
        for rest in combinations(sorted(labels-{min(labels)}),size-1):
            a = {min(labels),*rest}
            for x in trees(a):
                for y in trees(labels-a):
                    yield x,y

def run():
    switches = 0
    for n in [*range(3,12), 32, 100]:
        arcs,bags,links,path = scaffold(n)
        parents = defaultdict(list)
        children = defaultdict(list)
        for a,b in arcs:
            parents[b].append(a)
            children[a].append(b)
        nodes = set(parents)|set(children)
        assert len(nodes) == 4*n-3 and len(arcs) == len(set(arcs)) == 5*n-5
        expected = {"root": (0,2), "x": (1,0), "H": (2,1)}
        assert all((len(parents[v]), len(children[v])) == expected.get(v[0],(1,2)) for v in nodes)
        hybrids = sorted(v for v in nodes if len(parents[v]) == 2)
        moral = arcs + [tuple(parents[v]) for v in hybrids]
        verify_decomposition(nodes,moral,bags,links,2)
        verify_decomposition(nodes,moral,path,list(zip(range(len(path)-1),range(1,len(path)))),3)
        if n > 11:
            continue
        full = set()
        def ancestors(u, chosen):
            chain = set()
            while u not in chain:
                chain.add(u)
                if not parents[u]:
                    return chain
                u = parents[u][chosen.get(u,0)]
            raise AssertionError("cycle")
        for bits in product(range(2), repeat=n-1):
            chosen = dict(zip(hybrids,bits))
            paths = [ancestors(("x",i),chosen) for i in range(n)]
            if not any(bits):
                assert set.union(*paths) == nodes
            for a,b,c in combinations(range(n),3):
                for i,j,k in ((a,b,c),(a,c,b),(b,c,a)):
                    if paths[i] & paths[j] - paths[k]:
                        full.add((i,j,k))
            switches += 1
        assert len(full) == n*(n-1)*(n-2)//2
    rng = Random(235)
    checked = 0
    for n in range(1,7):
        profiles = [profile(t) for t in trees(set(range(n)))]
        possible = sorted(set.union(*profiles))
        inputs = (range(1 << len(possible)) if n <= 4 else
                  [rng.getrandbits(len(possible)) for _ in range(200)])
        for mask in inputs:
            obs = {t for i,t in enumerate(possible) if mask>>i & 1}
            width, result = witness(n,obs)
            feasible = any(obs <= t for t in profiles)
            assert width == (int(n>1) if feasible else 2)
            if feasible:
                assert obs <= profile(result)
            checked += 1
    print(f"{checked} observation sets; {switches} full DAG switchings; two moral graph decompositions through 100 leaves")

if __name__ == "__main__":
    run()
