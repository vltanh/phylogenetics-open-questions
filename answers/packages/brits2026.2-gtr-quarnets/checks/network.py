"""Compare reconstruction with incidences computed directly from a binary cactus."""
from functools import lru_cache
from itertools import combinations, product
from math import prod
from verify import PI, PHI, Q, distribution, gtr, switched_tree
from gtr_quarnets import basis_norms, decode, failure_witness, transform, triples
from sectors import reconstruct


def tree_table(tree, labels):
    """Prune one switched tree, indexing messages only by their descendant patterns."""
    nbr = {}
    for x,y in tree:
        nbr.setdefault(x, set()).add(y)
        nbr.setdefault(y, set()).add(x)
    root = next(x for x in nbr if len(nbr[x]) > 1)
    visit = [(root,None)]
    for x, p in visit:
        visit.extend((v,x) for v in nbr[x] if v != p)
    assert len(visit) == len(nbr)
    children, below = {}, {}
    for x,p in reversed(visit):
        children[x] = tuple(nbr[x] - {p})
        below[x] = ([labels.index(x)] if x in labels else [])
        for child in children[x]:
            below[x].extend(below[child])

    @lru_cache(None)
    def likelihood(x, pattern):
        if x in labels:
            assert len(pattern) == 1
            return tuple(Q(i == pattern[0]) for i in range(len(PI)))
        messages, offset = [], 0
        for child in children[x]:
            if not below[child]:
                continue
            end = offset + len(below[child])
            vals = likelihood(child, pattern[offset:end])
            offset = end
            M = tree[tuple(sorted((x,child)))]
            messages.append([sum(p*q for p,q in zip(row, vals)) for row in M])
        return tuple(prod((msg[i] for msg in messages), start=Q(1)) for i in range(len(PI)))

    for pattern in product(range(len(PI)), repeat=len(labels)):
        vals = likelihood(root, tuple(pattern[i] for i in below[root]))
        yield pattern, sum(p*q for p,q in zip(PI,vals))


def marginal(switchings, labels):
    data = {}
    for weight, tree in switchings:
        for pattern,p in tree_table(tree, labels):
            data[pattern] = data.get(pattern, Q(0)) + weight*p
    assert sum(data.values()) == 1 and min(data.values()) > 0
    return data


def incidence(edges, labels, cycles):
    """Extract sectors by removing vertices, with adjacency read straight from the cycles."""
    nbr = {}
    for x,y in edges:
        nbr.setdefault(x,set()).add(y)
        nbr.setdefault(y,set()).add(x)
    assert all(len(n) == (1 if v in labels else 3) for v,n in nbr.items())
    internal = set(nbr) - set(labels)
    blocks = list(cycles)
    for cycle in cycles:
        internal.difference_update(cycle)
    blocks.extend((v,) for v in internal)

    def hanging(start, block):
        seen = set(block)
        todo = [start]
        for x in todo:
            seen.add(x)
            todo.extend(nbr[x] - seen)
            seen.update(todo)
        return frozenset(seen & set(labels))

    views = {}
    for block in blocks:
        parts = [hanging(v,block) for x in block for v in nbr[x] - set(block)]
        if len(block) == 1:
            views[frozenset(parts)] = None, frozenset()
        else:
            linked = frozenset(frozenset((x,y)) for x,y in zip(parts, parts[1:]+parts[:1]))
            views[frozenset(parts)] = (parts[-1] if len(block) > 3 else None), linked
    return views


def check_graph():
    labels = tuple(range(8))
    cycles = [(10,11,12,13,14), (20,21,22), (30,31,32)]
    graph = [(0,10), (1,11), (2,40), (7,40), (12,40), (13,20),
             (14,30), (3,21), (4,22), (5,31), (6,32)]
    for cycle in cycles:
        graph.extend(zip(cycle, cycle[1:]+cycle[:1]))
    edges = {tuple(sorted(e)): Q(4+(i%3), 5+(i%3)) for i,e in enumerate(graph)}
    choices = [((cycle[0],cycle[-1]), (cycle[-2],cycle[-1])) for cycle in cycles]
    raw = {e:gtr(s) for e,s in edges.items()}
    trees = list(switched_tree(raw, choices))
    p = [Q(2,5), Q(3,7), Q(4,9)]
    weights = [prod(t if i == 0 else 1-t for t,i in zip(p,bits))
               for bits in product((0,1),repeat=len(cycles))]
    assert sum(weights) == 1
    switchings = list(zip(weights, trees, strict=True))
    norms, coeff = basis_norms(PI, PHI), triples(PI,PHI)
    triplets, quarnets = {}, {}
    for taxa in combinations(labels,4):
        table = marginal(switchings, taxa)
        if taxa == (0,2,3,5):
            assert table == distribution(edges, choices, gtr, taxa, PI, weights)
        T = transform(table, PHI)
        kind, detail = decode(T, norms, coeff)
        for skip in range(4):
            key = frozenset(taxa) - {taxa[skip]}
            tri = {pat[:skip]+pat[skip+1:]:v for pat,v in T.items() if pat[skip] == 0}
            assert triplets.setdefault(key, tri) == tri
        if kind == "four cycle":
            value = tuple(taxa[i] for i in detail)
        else:
            value = frozenset(frozenset(taxa[i] for i in side) for side in detail)
        quarnets[frozenset(taxa)] = kind, value
    failures = {t for t,T in triplets.items() if failure_witness(T, norms, coeff) is not None}
    assert {v[0] for v in quarnets.values()} == {
        "tree", "single triangle", "double triangle", "four cycle"}
    observed = reconstruct(labels, failures, quarnets)
    expected = incidence(edges, labels, cycles)
    assert expected == observed, (expected, observed)
    for taxa in combinations(labels, 3):
        active = frozenset(taxa) in failures
        site, = reconstruct(taxa, failures, {}).values()
        assert (len(site[1]) == 3) == active


if __name__ == "__main__":
    check_graph()
    print("Exact population marginals recover the cactus incidences and cycle orientation.")
