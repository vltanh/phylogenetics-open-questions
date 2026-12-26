"""Exact split-metric checks. Vertices are binary split-choice vectors."""
from functools import cache
from itertools import combinations, product

def distance(a, b, weights):
    return sum(w for j, w in enumerate(weights) if (a ^ b) >> j & 1)

def median(a, b, c):
    return (a & b) | (a & c) | (b & c)

def paths(a, b, vertices):
    if a == b:
        yield ()
        return
    for j in range((a ^ b).bit_length()):
        nxt = a ^ (1 << j)
        if (a ^ b) >> j & 1 and nxt in vertices:
            edge = tuple(sorted((a, nxt)))
            for tail in paths(nxt, b, vertices):
                yield (edge,) + tail

def path_cost(edges, weights):
    return sum(distance(a, b, weights) for a, b in edges)

def union_oracle(demands, vertices, weights):
    # Directly enumerate unions of shortest paths. Prune supersets at each step.
    families = {frozenset()}
    for a, b in demands:
        choices = [frozenset(p) for p in paths(a, b, vertices)]
        unions = {used | p for used in families for p in choices}
        families = set()
        for u in sorted(unions, key=len):
            if not any(v <= u for v in families):
                families.add(u)
    return min(path_cost(f, weights) for f in families)

def star_cost(source, targets, weights):
    @cache
    def h(c):
        common = (1 << len(weights)) - 1
        for j, y in enumerate(targets):
            if c >> j & 1:
                common &= source ^ y
        return distance(0, common, weights)
    @cache
    def below(c):
        if c.bit_count() < 2:
            return 0
        a = (c - 1) & c
        costs = []
        while a:
            b = c ^ a
            if a < b:
                costs.append(below(a) + below(b) + h(a) + h(b) - 2*h(c))
            a = (a - 1) & c
        return min(costs)
    all_targets = (1 << len(targets)) - 1
    return (below(all_targets) + h(all_targets)) if targets else 0

def pair_saving(ab, cd, weights):
    a, b = ab
    c, d = cd
    dist = lambda x, y: distance(x, y, weights)
    s = dist(a,b) + dist(c,d)
    u, v = dist(a,c) + dist(b,d), dist(a,d) + dist(b,c)
    return 0 if max(u,v)>s else (s-min(u,v))//2

def weak(terminals, dim):
    for four in combinations(terminals, 4):
        classes = {tuple((x >> j & 1) ^ (four[0] >> j & 1) for x in four)
                   for j in range(dim)}
        if sum(sum(c)==2 for c in classes) == 3:
            return False
    return True


def check_octahedron(gates, vertices):
    swaps = [e for e in combinations(gates, 2) if (e[0] ^ e[1]).bit_count() == 2]
    choices = [list(paths(a, b, vertices)) for a, b in swaps]
    assert all(len(menu) == 2 for menu in choices)
    networks = {frozenset(e for path in selection for e in path)
                for selection in product(*choices)}
    for weights in ((1, 1, 1, 1), (2, 3, 5, 7), (101, 2, 5, 2)):
        def d(a, b):
            return distance(a, b, weights)
        underlying = {e for e in combinations(gates, 2) if all(
            d(*e) < d(e[0], z) + d(e[1], z) for z in gates if z not in e)}
        assert underlying == set(swaps)
        interactions = {frozenset((p, q)) for p, q in combinations(swaps, 2)
                        if pair_saving(p, q, weights) > 0}
        reached = {swaps[0]}
        while True:
            enlarged = reached.union(*(pair for pair in interactions if pair & reached))
            if enlarged == reached:
                break
            reached = enlarged
        assert reached == underlying and not set.intersection(*(set(e) for e in swaps))
        for color in product((0, 1), repeat=len(gates)):
            part = dict(zip(gates, color))
            crossing = [e for e in swaps if part[e[0]] != part[e[1]]]
            for triangle in combinations(crossing, 3):
                assert not all(frozenset(pair) in interactions
                               for pair in combinations(triangle, 2))
        optimum = min(path_cost(network, weights) for network in networks)
        assert 2 * optimum == sum(d(*edge) for edge in swaps)
        assert optimum == 3 * sum(weights)
        for level in (1, 3):
            spokes = {tuple(sorted((x, y))) for x in gates for y in vertices
                      if y.bit_count() == level and (x ^ y).bit_count() == 1}
            assert spokes in networks and path_cost(spokes, weights) == optimum
    print('Weighted gate optima, triangle partitions and the cut condition passed.')

def run():
    pair_tests = star_tests = 0
    for dim in (2,3):
        cube = set(range(1 << dim))
        for n in range(3, min(6,len(cube))+1):
            for x in combinations(cube,n):
                if not weak(x,dim):
                    continue
                # Repeated or constant columns use the full cube as an auxiliary host.
                signatures = {tuple(((u ^ x[0]) >> i) & 1 for u in x) for i in range(dim)}
                reduced = len(signatures) == dim and all(any(s) for s in signatures)
                v = cube if not reduced else {u for u in cube if all(
                    any((u ^ y) & ((1 << i) | (1 << j)) == 0 for y in x)
                    for i, j in combinations(range(dim), 2))}
                weights = tuple(range(1,dim+1))
                demands = list(combinations(x,2))
                for ab, cd in combinations(demands,2):
                    actual = union_oracle((ab,cd),v,weights)
                    assert actual == sum(distance(*e,weights) for e in (ab,cd))-pair_saving(ab,cd,weights)
                    pair_tests += 1
                for root in x:
                    tips = tuple(y for y in x if y != root)
                    assert star_cost(root,tips,weights) == union_oracle([(root,y) for y in tips],v,weights)
                    star_tests += 1
    dim = 4
    weights = (2,3,5,7)
    vertices = set(range(1,15))
    gates = tuple(v for v in vertices if v.bit_count()==2)
    assert weak(gates,dim) and all(median(*t) in vertices for t in product(gates,repeat=3))
    for a,b in combinations(vertices,2):
        assert next(paths(a,b,vertices),None) is not None
    check_octahedron(gates, vertices)
    demands = list(combinations(gates,2))
    for ab,cd in combinations(demands,2):
        assert union_oracle((ab,cd),vertices,weights) == sum(distance(*e,weights) for e in (ab,cd))-pair_saving(ab,cd,weights)
        pair_tests += 1
    for root in gates:
        remaining = [p for p in gates if p!=root]
        for r in range(1,6):
            for tips in combinations(remaining,r):
                assert star_cost(root,tips,weights) == union_oracle([(root,y) for y in tips],vertices,weights)
                star_tests += 1
    print(f'{pair_tests} pairs of demands and {star_tests} star demands matched exact path-union oracles, including weighted octahedral gates')

if __name__=='__main__':
    run()
