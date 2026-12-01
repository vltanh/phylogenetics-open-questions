"""Independent graph-switching audit of the distinct-unweighted reduction.

Scores are read from actual DAG switchings, not from gall-port predicates.
The decoder is checked against those scores. Seeded finite checks corroborate
the arbitrary-size proof; they are not a proof of the reduction.
"""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import json
import random

from dag_audit import addresses, expand, topology, triple


def instance(n, edges):
    """Variable taxa 0..n-1; a=n, c=n+1; private b,z thereafter."""
    a, c = n, n + 1
    blocks = []
    for e, (u, v) in enumerate(edges):
        assert 0 <= u < n and 0 <= v < n and u != v
        b, z = n + 2 + 2 * e, n + 3 + 2 * e
        block = [triple(a,b,z), triple(a,z,c), triple(b,z,a), triple(c,z,b),
                 triple(u,b,a), triple(b,z,u), triple(v,b,a), triple(b,z,v),
                 triple(z,v,u)]
        assert len(set(block)) == 9
        blocks.append(block)
    observations = set(t for block in blocks for t in block)
    assert len(observations) == 9 * len(edges)
    return blocks, observations, tuple(range(n + 2 + 2 * len(edges)))


def tree(labels):
    labels = tuple(labels)
    assert labels
    if len(labels) == 1:
        return ('L', labels[0])
    return ('T', ('L', labels[0]), tree(labels[1:]))


def canonical(n, edges, order):
    assert edges
    left = [n, *order, *(n + 2 + 2 * e for e in range(len(edges)))]
    below = [n + 3 + 2 * e for e in range(len(edges))]
    return ('R', tuple(('L', x) for x in left), (('L', n+1),), tree(below))


def rename(term, mapping):
    if term[0] == 'L':
        return ('L', mapping[term[1]])
    if term[0] == 'T':
        return ('T', rename(term[1], mapping), rename(term[2], mapping))
    return ('R', tuple(rename(t,mapping) for t in term[1]),
            tuple(rename(t,mapping) for t in term[2]), rename(term[3],mapping))


def random_network(labels, rng, gall_budget=4):
    labels = list(labels)
    rng.shuffle(labels)
    if len(labels) == 1:
        return ('L', labels[0])
    k = rng.randrange(1, len(labels))
    if not gall_budget or rng.random() < .4:
        b = rng.randrange(gall_budget + 1)
        return ('T', random_network(labels[:k],rng,b),
                random_network(labels[k:],rng,gall_budget-b))
    # A nonempty high part rules out an empty two-edge parallel gall.
    high, below = labels[:k], labels[k:]
    chunks = []
    while high:
        j = rng.randrange(1, len(high)+1)
        chunks.append(high[:j])
        high = high[j:]
    budgets = [0] * (len(chunks)+1)
    for _ in range(gall_budget-1):
        budgets[rng.randrange(len(budgets))] += 1
    children = [random_network(c,rng,budgets[i]) for i,c in enumerate(chunks)]
    cut = rng.randrange(len(children)+1)
    return ('R', tuple(children[:cut]), tuple(children[cut:]),
            random_network(below,rng,budgets[-1]))


def displayed_queries(term, queries):
    """Existential reticulation switchings and rooted-tree LCA depth."""
    _, arcs, leaves = expand(term)
    parents, order = topology(arcs)
    root = order[0]
    retics = [v for v in order if len(parents[v]) == 2]
    assert all(len(parents[v]) <= 2 for v in order)
    answers = set()
    for choice in product(*(sorted(parents[v]) for v in retics)):
        selected = dict(zip(retics,choice))
        anc, depth = {root:{root}}, {root:0}
        for v in order[1:]:
            p = selected[v] if v in selected else next(iter(parents[v]))
            anc[v] = anc[p] | {v}
            depth[v] = depth[p]+1
        def lca_depth(x,y):
            return max(depth[v] for v in anc[leaves[x]] & anc[leaves[y]])
        for x,y,z in queries-answers:
            if lca_depth(x,y) > max(lca_depth(x,z),lca_depth(y,z)):
                answers.add((x,y,z))
    return answers, len(retics)


def decode(n, code):
    # First separation of global a,c. No good block exists if it is absent.
    d = next((i for i,(p,q) in enumerate(zip(code[n],code[n+1])) if p != q),None)
    if d is None:
        return [0]*n
    return [code[v][d][1] if len(code[v]) > d and code[v][d] is not None else 0
            for v in range(n)]


def verify(seed=20261129):
    rng = random.Random(seed)
    counts = Counter()
    max_retics = 0
    for n in range(2,6):
        all_edges = [(u,v) for u in range(n) for v in range(n) if u != v]
        for trial in range(12):
            # Sampling with replacement also verifies distinct observations for
            # parallel source arcs carrying different private-taxon identities.
            edges = [rng.choice(all_edges) for _ in range(1+trial%5)]
            blocks, queries, taxa = instance(n,edges)
            counts['source_instances'] += 1
            optimum = max(sum(p.index(u) < p.index(v) for u,v in edges)
                          for p in permutations(range(n)))
            for order in list(permutations(range(n)))[:24]:
                term = canonical(n,edges,order)
                shown, retics = displayed_queries(term,queries)
                expected = 8*len(edges)+sum(order.index(u) < order.index(v) for u,v in edges)
                assert len(shown) == expected, (n,edges,order,len(shown),expected)
                assert retics == 1
                counts['canonical_equalities'] += 1
            base = canonical(n,edges,range(n))
            terms = [random_network(taxa,rng,4) for _ in range(24)]
            for trial2 in range(48):
                image = list(taxa)
                for _ in range(1+trial2%4):
                    x,y = rng.sample(taxa,2)
                    image[x],image[y] = image[y],image[x]
                terms.append(rename(base,dict(zip(taxa,image))))
            terms.append(base)
            for term in terms:
                shown,retics = displayed_queries(term,queries)
                max_retics = max(max_retics,retics)
                ranks = decode(n,addresses(term))
                forward = sum(ranks[u] < ranks[v] for u,v in edges)
                assert len(shown) <= 8*len(edges)+forward <= 8*len(edges)+optimum
                good = 0
                for (u,v),block in zip(edges,blocks):
                    structural = sum(t in shown for t in block[:8])
                    data = block[8] in shown
                    assert structural+data <= 8+(ranks[u]<ranks[v])
                    good += structural == 8
                    counts['blockwise_inequalities'] += 1
                    counts['good_block_data_implications'] += structural == 8 and data
                counts['networks_with_multiple_good_blocks'] += good >= 2
                counts['competing_dag_inequalities'] += 1
                counts['queried_triplets'] += len(queries)
    assert counts['networks_with_multiple_good_blocks'] > 100
    assert counts['good_block_data_implications'] > 100
    return {'status':'passed','seed':seed, **dict(counts),
            'maximum_competing_reticulations':max_retics,
            'score_method':'actual DAG switchings and rooted-tree LCA depths',
            'scope':'finite corroboration; not an arbitrary-size proof',
            'lean_compiled':False}


if __name__ == '__main__':
    result = verify()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
