"""Check branch replies against grafted-tree quartets, then enumerate every fixed query family."""
from collections import deque
from functools import lru_cache
from itertools import combinations
from placement import Placement, adjacency, edge


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((a,b) for i in range(1,n) for a in shapes(i) for b in shapes(n-i))


def decode(shape):
    edges = []
    def add(sub, parent):
        v = len(edges)+1
        edges.append((parent,v))
        if sub is not None:
            for child in sub:
                add(child,v)
    add(shape,0)
    return edges


def distances(graph, source):
    seen = {source: 0}
    queue = deque([source])
    while queue:
        v = queue.popleft()
        for u in graph[v]:
            if u not in seen:
                seen[u] = seen[v]+1
                queue.append(u)
    return seen


def oracle_for(old, target):
    a,b = target
    extended = (old-{target}) | {edge(a,-1),edge(b,-1),(-2,-1)}
    graph = adjacency(extended)
    table = {v: distances(graph,v) for v in graph if len(graph[v]) == 1}
    def ask(x, a, b, c):
        scores = ((table[x][a]+table[b][c],a),
                  (table[x][b]+table[a][c],b),
                  (table[x][c]+table[a][b],c))
        best = min(scores)
        assert sum(s[0] == best[0] for s in scores) == 1
        return best[1]
    return ask


def main():
    cases = batches = 0
    for n in range(3,9):
        for shape in shapes(n-1):
            placer = Placement(decode(shape))
            sites = list(placer.representatives)
            transcripts = {}
            for target in placer.edges:
                answers = oracle_for(placer.edges,target)
                calls = []
                def record(*query):
                    calls.append(query)
                    return answers(*query)
                assert placer.place(-2, record) == target
                assert len(calls) <= (len(placer.edges)-1).bit_length()
                transcripts[target] = {v: answers(-2,*placer.representatives[v].values())
                                       for v in sites}
                cases += 1
            for size in range(len(sites)+1):
                for qset in combinations(sites,size):
                    seen = {}
                    for e,row in transcripts.items():
                        sig = tuple(row[q] for q in qset)
                        seen[sig] = seen.get(sig,0)+1
                    for e,row in transcripts.items():
                        cert = seen[tuple(row[q] for q in qset)] == 1
                        assert cert == all(v in qset for v in e if v in sites)
                    assert (len(seen) == len(placer.edges)) == (size == len(sites))
                    batches += 1
            # All distinct quartets give the least separation for some adjacent pair.
            leaves = [v for v,adj in adjacency(placer.edges).items() if len(adj) == 1]
            triples = list(combinations(leaves,3))
            rows = [tuple(ask(-2,*t) for t in triples)
                    for ask in (oracle_for(placer.edges,e) for e in placer.edges)]
            assert min(sum(x!=y for x,y in zip(a,b)) for a,b in combinations(rows,2)) == n-2
    print(f"{cases} grafted placements and {batches} fixed site batches checked on 3–8 leaves")


if __name__ == "__main__":
    main()
