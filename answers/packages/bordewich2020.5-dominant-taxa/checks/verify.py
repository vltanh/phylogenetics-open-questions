"""Exhaustive four-label comparison to independent tree/cycle decompositions."""
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from decompose import analyze, cell_key


def tree_triples(tree):
    if isinstance(tree, int):
        return {tree}, set()
    left, lt = tree_triples(tree[0])
    right, rt = tree_triples(tree[1])
    triples = lt | rt
    for side, other in ((left, right), (right, left)):
        triples.update((a, b, c) for a, b in combinations(sorted(side), 2) for c in other)
    return left | right, triples


def masks(trips):
    return frozenset((cell_key(a, b, c), c) for a, b, c in trips)


def cherry(a, b):
    if a is None: return b
    if b is None: return a
    return (a, b)


def chain(xs, bottom):
    for x in reversed(xs):
        bottom = cherry(x, bottom)
    return bottom


def partitions(xs):
    if not xs:
        yield ()
        return
    x, *rest = xs
    for p in partitions(rest):
        yield ((x,),) + p
        for i in range(len(p)):
            yield p[:i] + ((x,) + p[i],) + p[i+1:]


@lru_cache(None)
def oracle_families(labels, k):
    """Return sets of switched trees, by binary root forks or a root gall."""
    if len(labels) == 1:
        return {frozenset(labels)}
    result = set()
    for parts in partitions(labels):
        if len(parts) < 2:
            continue
        if len(parts) == 2:
            for left, right in product(*(oracle_families(c, k) for c in parts)):
                result.add(frozenset(product(left, right)))
        elif k == 1:
            for perm in permutations(parts):
                for j in range(len(parts) - 1):
                    for families in product(*(oracle_families(c, k) for c in perm)):
                        ts = set()
                        for chosen in product(*families):
                            left, right, bottom = chosen[:j], chosen[j:-1], chosen[-1]
                            ts.add(cherry(chain(left, bottom), chain(right, None)))
                            ts.add(cherry(chain(left, None), chain(right, bottom)))
                        result.add(frozenset(ts))
    return result


@lru_cache(None)
def possible(labels, k):
    return {masks(set().union(*(tree_triples(t)[1] for t in f)))
            for f in oracle_families(tuple(labels), k)}


def graph_profile(network):
    leaves = network['leaves']
    parents = {}
    for u, v in network['arcs']:
        parents.setdefault(v, []).append(u)
    assert all(len(ps) in (1, 2) for ps in parents.values())
    root = network['root']
    assert root not in parents
    graph = {}
    for u, v in network['arcs']:
        graph.setdefault(u, []).append(v)
    for u, vs in graph.items():
        assert len(vs) == (1 if len(parents.get(u, [])) == 2 else 2)
    assert set(parents) - set(graph) == set(leaves)
    assert all(len(parents[v]) == 1 for v in leaves)
    retics = [v for v, ps in parents.items() if len(ps) == 2]
    # Tarjan block extraction on the actual undirected output; count hybrid
    # vertices in each nontrivial block independently of the gadget labels.
    adj = {v: set() for v in set(parents) | {root}}
    for u, v in network['arcs']:
        adj[u].add(v)
        adj[v].add(u)
    order, stack, levels = {}, [], [0]
    def blocks(u, parent):
        order[u] = len(order)
        low = order[u]
        for v in adj[u]:
            if v == parent:
                continue
            if v not in order:
                stack.append((u, v))
                child = blocks(v, u)
                low = min(low, child)
                if child >= order[u]:
                    block = set()
                    while True:
                        edge = stack.pop()
                        block.update(edge)
                        if edge == (u, v):
                            break
                    if len(block) >= 3:
                        levels.append(len(block.intersection(retics)))
            elif order[v] < order[u]:
                stack.append((u, v))
                low = min(low, order[v])
        return low
    blocks(root, None)
    assert len(order) == len(adj) and max(levels) == network['level']
    displayed = set()
    for selected in product(*(parents[v] for v in retics)):
        choices = dict(zip(retics, selected))
        def visit(u):
            if u in leaves:
                return leaves[u]
            sub = [visit(v) for v in graph[u] if v not in choices or choices[v] == u]
            if len(sub) == 2: return cherry(*sub)
            return sub[0] if sub else None
        displayed.update(tree_triples(visit(root))[1])
    return masks(displayed)


def exhaustive():
    leaves = tuple(range(4))
    keys = list(combinations(leaves, 3))
    outcomes = [0, 0]
    outputs = 0
    strict = 0
    for obs in product(range(1, 8), repeat=4):
        trips = []
        for key, bits in zip(keys, obs):
            for i, z in enumerate(key):
                if bits >> i & 1:
                    trips.append((*[t for t in key if t != z], z))
        data = analyze(leaves, trips)
        seen = masks(trips)
        for k in range(2):
            fits = any(seen <= q for q in possible(leaves, k))
            local = all(any(masks(f['triplets']) <= q for q in possible(tuple(sorted(f['labels'])), k))
                        for f in data['factors'])
            assert fits == local
            outcomes[k] += fits
        if data['optimal_network'] is not None:
            network = data['optimal_network']
            assert seen <= graph_profile(network)
            assert all((network['level'] <= k) == any(seen <= q for q in possible(leaves,k)) for k in range(2))
            outputs += 1
            for f in data['factors']:
                for part in f['parts']:
                    if len(part) == 2:
                        u, v = set(leaves) - set(part)
                        def ext(x):
                            return {z if z != x else -1 for key,z in seen if key == cell_key(x,u,v)}
                        if ext(part[0]) != ext(part[1]): strict += 1
    assert strict
    print('2401 four-label profiles, feasible at caps 0 and 1:', *outcomes)
    print('checked emitted networks:', outputs, 'strict-dominance block occurrences:', strict)


def more():
    rng = Random(20261201)
    for n in range(3, 15):
        r = n - 1
        triples = []
        for x, y, z in combinations(range(n), 3):
            triples.append((y,z,x))
            if z == r:
                triples.append((x,y,r))
        assert analyze(list(range(n)), triples)['width'] == n
    for n in range(3, 12, 2):
        triples = [(0,1,2), (1,2,0), (0,2,1)]
        for m in range(3, n, 2):
            for a, b in combinations(range(m), 2):
                triples.extend([(a,b,m),(a,b,m+1)])
            bits = rng.randint(1,7)
            for a in range(m):
                cell = [a,m,m+1]
                for i,z in enumerate(cell):
                    if bits >> i & 1:
                        triples.append((*[t for t in cell if t != z],z))
        data = analyze(list(range(n)),triples)
        assert data['width'] == 3
        assert data['optimal_network']['level'] == 2
        assert masks(triples) <= graph_profile(data['optimal_network'])
    print('12 unbounded-width examples; 5 nested width-three constructions')


if __name__ == '__main__':
    exhaustive()
    more()
