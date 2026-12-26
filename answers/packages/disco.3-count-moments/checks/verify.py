"""Check the distance matrices, BME prefix optima and small-duplication coefficients."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod


def path(tree, source, target, previous=None):
    if source == target:
        return (source,)
    for child in tree[source]:
        if child != previous:
            tail = path(tree, child, target, source)
            if tail is not None:
                return (source, *tail)
    return None


def adjacency(edges):
    tree = {}
    for left, right in edges:
        tree.setdefault(left, []).append(right)
        tree.setdefault(right, []).append(left)
    return tree


def caterpillar(leaves):
    nodes = tuple(range(len(leaves) - 2))
    return adjacency([
        *zip(nodes, nodes[1:]),
        (leaves[0], nodes[0]),
        *zip(leaves[1:-1], nodes),
        (leaves[-1], nodes[-1]),
    ])


def distance_on_restriction(tree, observed, a, b):
    route = path(tree, a, b)
    route_set = set(route)
    branching = sum(
        any(v in path(tree, a, c) and path(tree, v, c)[1] not in route_set
            for c in observed - {a, b})
        for v in route[1:-1]
    )
    return 1 + branching


def distance_matrix(tree, survival, cutoff):
    leaves = tuple(survival)
    pairs = tuple(combinations(leaves, 2))
    denominator = dict.fromkeys(pairs, Q(0))
    numerator = dict.fromkeys(pairs, Q(0))
    for order in range(cutoff, len(leaves) + 1):
        for mask in combinations(leaves, order):
            retained = set(mask)
            mass = prod(survival[x] if x in retained else 1 - survival[x] for x in leaves)
            for a, b in combinations(mask, 2):
                denominator[a, b] += mass
                numerator[a, b] += mass * distance_on_restriction(tree, retained, a, b)
    return {pair: numerator[pair] / denominator[pair] for pair in pairs}


def bme(tree, matrix):
    return sum(value * Q(1, 2 ** (len(path(tree, *pair)) - 2))
               for pair, value in matrix.items())


def are_additive(leaves, matrix):
    for a, b, c, d in combinations(leaves, 4):
        sums = sorted((matrix[a,b] + matrix[c,d], matrix[a,c] + matrix[b,d],
                       matrix[a,d] + matrix[b,c]))
        if sums[1] != sums[2]:
            return False
    return True


def heterogeneous():
    leaves = "ABCDE"
    tree = caterpillar(leaves)
    p = dict(zip(leaves, (Q(1,2), Q(1,3), Q(1,2), Q(1,2), Q(1,3))))
    d = distance_matrix(tree, p, 4)
    sums = d["A","B"] + d["D","E"], d["A","D"] + d["B","E"], d["A","E"] + d["B","D"]
    assert sums == (Q(4), Q(77,12), Q(32,5)), sums
    assert are_additive(leaves, distance_matrix(tree, p, 2))

    leaves = "ABCDEF"
    tree = caterpillar(leaves)
    neighbor = caterpillar("ABCFED")
    p = dict(zip(leaves, (Q(1,100), Q(1), Q(1), Q(1,1000), Q(1,100), Q(1,50))))
    d = distance_matrix(tree, p, 4)
    assert are_additive(leaves, distance_matrix(tree, p, 2))
    delta = bme(neighbor, d) - bme(tree, d)
    assert delta < -Q(1,50), delta
    u = (d["A","F"] + d["B","F"] + 2*d["C","F"])/4
    v = (d["A","D"] + d["B","D"] + 2*d["C","D"])/4
    assert delta == (u + d["D","E"] - v - d["E","F"])/4
    print('Exact quartet sums', *sums)
    print("NNI score change", delta)
    for pair in ["AF", "BF", "CF", "AD", "BD", "CD", "DE", "EF"]:
        print(pair, d[tuple(pair)])


def block_example():
    labels = 'ABCDEF'
    blocks = ('AB','C','D','EF')
    tree = caterpillar(labels)
    matrix = {}
    for i,j in combinations(labels, 2):
        total = hits = 0
        for k in range(1,5):
            for keep in combinations(blocks,k):
                S = set(''.join(keep))
                if {i,j} <= S and len(S) >= 4:
                    weight = Q(3**(4-k),256)
                    total += weight * distance_on_restriction(tree,S,i,j)
                    hits += weight
        assert hits >= Q(7,256)
        matrix[i,j] = total/hits
    def trees(S):
        if len(S) == 3:
            yield adjacency([(0,i) for i in S])
            return
        for U in trees(S[:-1]):
            edges = {frozenset((v,w)) for v in U for w in U[v]}
            stem = len(S)-3
            for e in edges:
                v,w = e
                yield adjacency([tuple(f) for f in edges-{e}] + [(v,stem),(w,stem),(stem,S[-1])])
    other = adjacency([edge for h,pair in enumerate(('AB','CD','EF'))
                       for edge in [(3,h),(h,pair[0]),(h,pair[1])]])
    assert bme(tree,matrix) == Q(447,56)
    assert bme(other,matrix) == Q(221,28)
    assert not are_additive(labels,matrix)
    for k in range(4,7):
        for S in combinations(labels,k):
            data = {pair:matrix[pair] for pair in combinations(S,2)}
            costs = sorted(bme(U,data) for U in trees(S))
            assert len(costs) == {4:3,5:15,6:105}[k]
            best = sum(v*Q(1,2**(distance_on_restriction(other,set(S),*ij)-1))
                       for ij,v in data.items())
            assert costs[0] == best and costs[1]-costs[0] >= Q(5,56)
    print('Homogeneous block distances and unique wrong optima verified.')


def rare_tree(k):
    edges = []
    for i in range(k):
        edges += [(f'A{i}',f'a{i}'),(f'B{i}',f'a{i}'),(f'a{i}',f'c{i}'),(f'C{i}',f'c{i}')]
    edges += [('D0','c0')] if k == 1 else [('D0','r'),('r','c0'),('r','c1')]
    return adjacency(edges)


def rare_moments(k, mode, adjacent=1, probs=(Q(1,8),Q(1,4)),rare='AD'):
    U = rare_tree(k)
    labels = [v for v in U if v[0].isupper()]
    atoms = dict(zip([s for s in 'ABCD' if s not in rare],probs))
    def weight(x,on):
        if x[0] in rare:
            return 1
        p = atoms[x[0]]
        return p if on else 1-p
    z = dict.fromkeys(combinations('ABCD',2), Q(0))
    y = z.copy()
    for n in range(2,len(labels)+1):
        for subset in combinations(labels,n):
            S = set(subset)
            copies = {t:[x for x in S if x[0]==t] for t in 'ABCD'}
            mass = prod(weight(x,x in S) for x in labels)
            for ij in z:
                i,j = ij
                if not copies[i] or not copies[j] or any(len(copies[t]) != int(t in ij) for t in rare):
                    continue
                values = [distance_on_restriction(U,S,a,b) if n != 2 else adjacent
                          for a in copies[i] for b in copies[j]]
                z[ij] += mass
                y[ij] += mass * (min(values) if mode == 'min' else Q(sum(values),len(values)))
    return z,y


def contrasts(mode, *args):
    r,v = rare_moments(1,mode,*args)
    s,y = rare_moments(2,mode,*args)
    x = {ij:v[ij]/r[ij] for ij in r}
    b = {ij:(y[ij]-s[ij]*x[ij])/r[ij] for ij in r}
    def delta(z):
        return tuple(z[a,c]+z[b,d]-z['A','B']-z['C','D'] for a,c,b,d in ('ACBD','ADBC'))
    return delta(x), delta(b)


if __name__ == '__main__':
    heterogeneous()
    block_example()
    assert contrasts('min') == ((0,0),(Q(13,256),-Q(5,256)))
    assert contrasts('mean') == ((0,0),(Q(1,64),-Q(3,32)))
    args = 2, (Q(1,16), Q(1,2)), 'CD'
    assert contrasts('min',*args) == ((0,0),(Q(105,256),-Q(35,512)))
    assert contrasts('mean',*args) == ((0,0),(Q(233,512),-Q(5,512)))
    print('MiniNJ and within-family mean coefficients verified.')
