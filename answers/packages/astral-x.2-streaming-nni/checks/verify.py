"""Compare colored scores and unrestricted NNI paths with exact quartet enumeration."""
from itertools import combinations
from pathlib import Path
from random import Random
from math import ceil, log2
import json
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from counter import ForestCounter
from refine import branch_coloring, initialise, refine, static_count, swap
from run import as_newick, trees


def tree(names, rng):
    n = len(names)
    if n < 3:
        if n == 2:
            return {0:{1},1:{0}}, dict(enumerate(names))
        return {0:set()}, dict(enumerate(names))
    adj = {n: {0, 1, 2}, 0:{n},1:{n},2:{n}}
    for i in range(3, n):
        choices = [(u, v) for u in adj for v in adj[u] if u < v]
        a, b = rng.choice(choices)
        new = n + i - 2
        adj[a].remove(b)
        adj[b].remove(a)
        adj[a].add(new)
        adj[b].add(new)
        adj[new] = {a, b, i}
        adj[i] = {new}
    return adj, dict(enumerate(names))


def distances(graph, taxa):
    out = {}
    for x, a in taxa.items():
        stack = [(x,-1,0)]
        while stack:
            v, p, d = stack.pop()
            if v in taxa:
                out[a,taxa[v]] = d
            stack.extend((w,v,d+1) for w in graph[v] if w!=p)
    return out


def resolution(taxa, d):
    a,b,c,e = taxa
    four = (d[a,b]+d[c,e],d[a,c]+d[b,e],d[a,e]+d[b,c])
    assert four.count(min(four)) == 1
    return four.index(min(four))


def counted(genes, color):
    sums = [0, 0, 0]
    for G,taxa in genes:
        d = distances(G,taxa)
        for q in combinations(taxa.values(),4):
            if len({color[x] for x in q}) != 4:
                continue
            r = resolution(sorted(q,key=color.get), d)
            sums[r] += 1
    return tuple(sums)


def full(gene_states, T, taxa):
    D = distances(T,taxa)
    return sum(resolution(q, D) == r for q, r in gene_states)



def check_nni_locality(graph, taxa, edge, colors):
    original = distances(graph,taxa)
    grouped_quartets = [tuple(sorted(q,key=colors.get)) for q in combinations(taxa.values(),4)]
    for alternative in (1,2):
        moved = {v:set(row) for v,row in graph.items()}
        swap(moved,edge,alternative)
        changed = distances(moved,taxa)
        for q in grouped_quartets:
            before = resolution(q,original)
            after = resolution(q,changed)
            if len({colors[x] for x in q}) == 4:
                assert before == 0 and after == alternative
            else:
                assert before == after

def cached_vs_brute(genes, T, taxa):
    gene_states=[]
    for G, named in genes:
        D=distances(G,named)
        gene_states.extend((q,resolution(q,D)) for q in combinations(named.values(),4))
    x = {k:set(v) for k,v in T.items()}
    trace = []
    result, steps, gain = refine(T, taxa, genes, on_move=trace.append)
    assert steps == len(trace) and gain == sum(t[2] for t in trace)
    expected = []
    optimality_checks = 0
    while True:
        origin_score = full(gene_states,x,taxa)
        choices = []
        for edge in sorted((u,v) for u in x for v in x[u] if u<v and u not in taxa and v not in taxa):
            for rule in (1,2):
                y = {k:set(v) for k,v in x.items()}
                swap(y,edge,rule)
                gain = full(gene_states,y,taxa) - origin_score
                optimality_checks += 1
                if gain>0:
                    choices.append((gain,edge,rule,y))
        if not choices:
            break
        gain,edge,rule,x = min(choices,key=lambda x:(-x[0],x[1],-x[2]))
        expected.append((edge,rule,gain))
    assert expected == trace and x == result
    return len(trace), optimality_checks


def main():
    rng=Random(498)
    direct, edges, moves, candidates = 0, 0, 0, 0
    for n in range(4,10):
        names=list(range(n))
        for j in range(10):
            genome=tuple(tree(sorted(rng.sample(names,rng.randint(2,n))),rng) for _ in range(6))
            order={i:rng.randrange(4) for i in names}
            dynamic=ForestCounter(genome,order)
            for _ in range(8):
                i=rng.choice(names)
                order[i]=rng.randrange(4)
                dynamic.paint(i,order[i])
                assert tuple(dynamic.values)==static_count(genome,order)==counted(genome,order)
                direct+=1
            candidate,taxa=tree(names,rng)
            initial, changes=initialise(candidate,taxa,genome)
            assert len(initial)==n-3
            assert max(changes.values(),default=0) <= 6*ceil(log2(n))
            for e,v in initial.items():
                colors=branch_coloring(candidate,taxa,e)
                assert v==counted(genome,colors)
                check_nni_locality(candidate,taxa,e,colors)
                edges+=1
            m,c=cached_vs_brute(genome,candidate,taxa)
            moves+=m
            candidates+=c

    start, named = tree(range(4),Random(2))
    other = {k:set(v) for k,v in start.items()}
    sole = next((u,v) for u in start for v in start[u] if u<v and u not in named and v not in named)
    swap(other,sole,1)
    after, steps, gain = refine(start, named, ((other, named),))
    assert after == other and steps == gain == 1
    seed, = trees("((x:0.01,'s with space':.2)90,(y,'z''z'))[seed];")
    candidate, = trees("((x,y),('s with space','z''z'));")
    new_graph, steps, new_gain = refine(*seed, (candidate,))
    new_tree, = trees(as_newick(new_graph, seed[1]))
    assert steps == new_gain == 1
    assert resolution(("x","y","s with space","z'z"), distances(*new_tree)) == 0
    print(json.dumps({"dynamic_recolors_vs_two_references":direct,
                      "initial_edge_tallies_vs_quartet_enumeration":edges,
                      "cached_accepted_moves":moves,
                      "exhaustive_nni_comparisons":candidates,
                      "escape_seed_cluster_possibility_gain": gain,
                      "newick_roundtrip_and_refinement": True},indent=2))


if __name__=="__main__":
    main()
