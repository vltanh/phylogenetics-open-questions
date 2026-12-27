"""Exact finite-grid checks for the quotient prior, using the Python standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, prod

from priors import cycles, quotient_volume, stabilizer_size


def graph_automorphisms(arcs, leaves):
    # Fix the two taxa. Only vertices with equal directed degrees can permute.
    vertices = set().union(*(set(e) for e in arcs))
    classes = defaultdict(list)
    for v in sorted(vertices):
        incoming = sum(b == v for a, b in arcs)
        outgoing = sum(a == v for a, b in arcs)
        classes[(incoming, outgoing, v if v in leaves else None)].append(v)
    edges = sorted(arcs)
    index = {arc: i for i, arc in enumerate(edges)}
    result = []
    for blocks in product(*(permutations(block) for block in classes.values())):
        f = {u: v for old, new in zip(classes.values(), blocks) for u, v in zip(old, new)}
        transformed = [(f[a], f[b]) for a, b in edges]
        if set(transformed) == arcs:
            result.append(tuple(index[edge] for edge in transformed))
    return result


def examples():
    base = {("root", "t"), ("t", "u"), ("t", "v")} | set(product(("u","v"), ("p","q")))
    return [("two twins", base | {("p", "A"), ("q", "B")}, 1),
            ("two twin pairs", base | {("p","z"), ("q","z"), ("z","w"),
                                       ("w","A"), ("w","B")}, 2)]


def twin_count(arcs):
    incoming = defaultdict(set)
    outgoing = defaultdict(set)
    for a, b in arcs:
        outgoing[a].add(b)
        incoming[b].add(a)
    bins = Counter((frozenset(incoming[v]), frozenset(outgoing[v]))
                   for v in set(incoming) | set(outgoing) if incoming[v] and outgoing[v])
    return sum(n * (n - 1) // 2 for n in bins.values())


def verify_grid(name, arcs, twins, q=2):
    action = graph_automorphisms(arcs, {"A", "B"})
    g, m = len(action), len(arcs)
    defects = Counter(m - len(cycles(p)) for p in action)
    assert defects[0] == 1 and defects[1] == defects[2] == 0
    assert defects[3] == twin_count(arcs) == twins
    orbit_mass = defaultdict(lambda: F(0))
    proposal_mass = defaultdict(lambda: F(0))
    accepted = defaultdict(lambda: F(0))
    selector = {}
    weights = ((F(2,3), F(1,3)) if q == 2 else (F(1,q),)*q)
    for x in product(range(q), repeat=m):
        y = min(tuple(x[i] for i in p) for p in action)
        mass = prod(weights[i] for i in x)
        o = {tuple(x[i] for i in p) for p in action}
        s = stabilizer_size(action,x)
        assert len(o)*s == g
        if x == y:
            selector[y] = mass
        proposal_mass[y] += mass
        orbit_mass[y] += mass / len(o)
        accepted[y] += mass * F(s,g)
    assert orbit_mass == selector == accepted
    assert sum(proposal_mass.values()) == 1
    assert sum(accepted.values()) == quotient_volume(action,weights)
    assert len(selector)*g == sum(q**len(cycles(p)) for p in action)
    # Type-respecting label permutations act freely on labelled names.
    trees = sum(sum(a == v for a,b in arcs) == 2 for v in set(a for a,b in arcs))
    retics = sum(sum(b == v for a,b in arcs) == 2 for v in set(b for a,b in arcs))
    labelings = factorial(trees)*factorial(retics)
    copies = labelings // g
    assert labelings == copies*g
    for y, raw in proposal_mass.items():
        s = stabilizer_size(action,y)
        assert copies * raw * F(s,labelings) == selector[y]
    uniform_volume = F(len(selector), q**m)
    excess = g*uniform_volume - 1 - F(twins,q**3)
    assert 0 <= excess <= F(g-1-twins,q**4)
    if twins == 2:
        assert excess == F(1,q**4)
    print(f"{name}, q={q}: g={g}, arcs={m}, distinct={len(selector)}, normalized volume={uniform_volume}")
    # A single atom has mass p; all other mass has an atomless distribution.
    atom = F(2,5)
    mixed = quotient_volume(action,[atom])
    if twins == 1:
        assert mixed == (1+atom**6)/2
    else:
        assert mixed == (1+2*atom**6+atom**8)/4


def main():
    one, two = examples()
    verify_grid(*one)
    verify_grid(*one, q=3)
    verify_grid(*two)
    # The source reports one symmetric topology among 18 on two taxa at r=2.
    assert F(1,2) / (17 + F(1,2)) == F(1,35)
    assert F(288,512) / (17 + F(288,512)) == F(9,281)
    print("Selector, pushforward, rejection sampler, fully labelled lift and mixed-atom identities agree.")


if __name__ == "__main__":
    main()
