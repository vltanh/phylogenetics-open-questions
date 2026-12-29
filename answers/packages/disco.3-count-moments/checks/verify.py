"""Check the counterexamples by exact enumeration of survival sets."""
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
print("five-taxon quartet sums:", *sums)
print("six-taxon NNI score change:", delta)
for pair in ["AF", "BF", "CF", "AD", "BD", "CD", "DE", "EF"]:
    print(pair, d[tuple(pair)])
