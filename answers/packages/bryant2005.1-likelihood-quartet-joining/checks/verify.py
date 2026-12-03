"""Independent topology and exact quartet-likelihood checks."""

from fractions import Fraction as F
from itertools import combinations
from random import Random
from math import lcm

from join import cfn_patterns, distance_weights, grid_weights, join


def gen_trees(size):
    if size == 3:
        yield ((-1,0),(-1,1),(-1,2))
        return
    vertex = 2-size
    for old in gen_trees(size-1):
        for index,(u,v) in enumerate(old):
            yield old[:index]+old[index+1:]+((u,vertex),(v,vertex),(vertex,size-1))


def graph(edges):
    adjacency = {}
    for a,b in edges:
        adjacency.setdefault(a,set()).add(b)
        adjacency.setdefault(b,set()).add(a)
    return adjacency


def tree_distances(adjacency,taxa):
    distances = {}
    for a in taxa:
        stack = [(a,None,0)]
        while stack:
            v,p,d = stack.pop()
            if v in taxa and a < v:
                distances[a,v] = d
            stack.extend((w,v,d+1) for w in adjacency[v] if w != p)
    return distances


def noisy_true_weights(dist,n,rng):
    weights = {}
    epsilon = F(2,n)-F(1,64)
    for key in combinations(range(n),4):
        quartet = []
        for j in range(1,4):
            side = (key[0],key[j])
            other = tuple(x for x in key if x not in side)
            quartet.append(dist[side]+dist[other])
        target = min(range(3),key=quartet.__getitem__)
        decoy = rng.choice([i for i in range(3) if i != target])
        weights[key] = tuple(1-epsilon if i == target else epsilon if i == decoy else F(0)
                             for i in range(3))
    return weights


def tree_tests():
    rng = Random(1498)
    runs = 0
    for n in range(4,8):
        for edges in gen_trees(n):
            adjacency = graph(edges)
            dist = tree_distances(adjacency,set(range(n)))
            _, steps = join(range(n),noisy_true_weights(dist,n,rng))
            for new,(a,b) in enumerate(steps,n):
                na,nb = adjacency.pop(a),adjacency.pop(b)
                assert na == nb and len(na) == 1
                parent = na.pop()
                adjacency[new] = adjacency.pop(parent) - {a,b}
                survivor = next(iter(adjacency[new]))
                adjacency[survivor].remove(parent)
                adjacency[survivor].add(new)
            runs += 1
    return runs


def classical(taxa, raw):
    active = list(taxa)
    new = max(active)
    pairs = raw.copy()
    output = []
    while len(active) > 3:
        totals = dict.fromkeys(active,F(0))
        for (i,j),d in pairs.items():
            totals[i] += d
            totals[j] += d
        a,b = min(pairs,key=lambda pair:((len(active)-2)*pairs[pair]-sum(totals[i] for i in pair),pair))
        output.append((a,b))
        rest = [v for v in active if v not in (a,b)]
        new += 1
        updated = {pair:pairs[pair] for pair in combinations(rest,2)}
        for v in rest:
            updated[v,new] = (pairs[tuple(sorted((a,v)))]+pairs[tuple(sorted((b,v)))]-pairs[a,b])/2
        pairs = updated
        active = [*rest,new]
    return output


def distance_tests():
    rng=Random(401)
    for count in range(4,10):
        for _ in range(15):
            taxa = list(range(count))
            raw = {pair:F(rng.randrange(-11,30),rng.randrange(1,10))
                   for pair in combinations(taxa,2)}
            weights = distance_weights(raw,F(1,1024))
            assert join(taxa,weights)[1] == classical(taxa,raw)
    return 90


def likelihood_tests():
    for true in (1,2,3):
        p = cfn_patterns((F(1,2),)*5,(0,true))
        assert sum(p) == 1 and min(p) > 0
        denom=lcm(*(x.denominator for x in p))
        columns = [pattern for pattern, prob in zip(product_patterns(),p,strict=True)
                   for _ in range(int(denom*prob))]
        w=grid_weights(columns,(F(0),F(1,2)))[(0,1,2,3)]
        assert w[true-1] > max(x for j,x in enumerate(w,1) if j != true)
        assert join(range(4),{(0,1,2,3):w})[1]==[(0,true)]
    return 3


def product_patterns():
    return ((a,b,c,d) for a in (-1,1) for b in (-1,1) for c in (-1,1) for d in (-1,1))


if __name__ == "__main__":
    print(f"{tree_tests()} exhaustive binary trees under contaminated weights, {distance_tests()} "
          f"complete NJ comparisons, and {likelihood_tests()} exact character likelihood examples.")
