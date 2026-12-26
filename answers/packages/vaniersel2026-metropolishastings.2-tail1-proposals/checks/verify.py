"""Independent distance, outcome-multiplicity and inverse checks."""

from collections import defaultdict
from itertools import combinations, permutations, product

from tail1 import Move, Network


def all_networks(n, k):
    """Enumerate simple DAGs on a topological vertex order with rooted binary degrees."""
    assigned = {0: 1}

    def search(i, leaves, tree, retic, arcs):
        if leaves + tree + retic == 0:
            if not any(assigned.values()):
                yield Network(arcs)
            return
        eligible = [v for v in assigned if assigned[v]]
        for role, left in enumerate((leaves, tree, retic)):
            if not left:
                continue
            indegree = (1, 1, 2)[role]
            outdegree = (0, 2, 1)[role]
            counts = [leaves, tree, retic]
            counts[role] -= 1
            for parents in combinations(eligible, indegree):
                for p in parents:
                    assigned[p] -= 1
                assigned[i] = outdegree
                yield from search(i + 1, *counts, arcs + tuple((p, i) for p in parents))
                del assigned[i]
                for p in parents:
                    assigned[p] += 1

    return search(1, n, n + k - 1, k, ())


def long_range_distance_one(network):
    """Apply the published delete/subdivide/test-distance/suppress/reattach definition."""
    u_new = max(network.parents) + 1
    for e in network.arcs:
        u, v = e
        if len(network.parents[u]) != 1 or len(network.children[u]) != 2:
            continue
        p, = network.parents[u]
        c, = network.children[u] - {v}
        for f in network.arcs - {e, (p, u), (u, c)}:
            a, b = f
            intermediate = (network.arcs - {e, f}) | {(a, u_new), (u_new, b)}
            undirected = defaultdict(set)
            for g, h in intermediate:
                undirected[g].add(h)
                undirected[h].add(g)
            if (u_new in undirected[u] or
                    not any(u_new in undirected[w] for w in undirected[u])):
                continue
            final = intermediate - {(p, u), (u, c)}
            final = [(u if g == u_new else g, u if h == u_new else h) for g, h in final]
            final += [(p, c), (u, v)]
            try:
                neighbor = Network(final)
            except ValueError:
                continue
            if neighbor.arcs != network.arcs:
                yield Move(e, f), neighbor.arcs


def verify_network(N):
    coarse = dict(long_range_distance_one(N))
    local = list(N.proposals())
    assert len({proposal for proposal, _ in local}) == len(local)
    assert {proposal: neighbor.arcs for proposal, neighbor in local} == coarse
    possible = defaultdict(list)
    for proposal, neighbor in local:
        inverse = N.reverse(proposal)
        returned = neighbor.apply(inverse)
        assert returned is not None and returned.arcs == N.arcs
        assert neighbor.reverse(inverse) == proposal
        possible[neighbor.arcs].append(proposal)
    for row, proposals in possible.items():
        assert 1 <= len(proposals) <= 2
        neighbor = Network(row)
        assert set(N.descriptors_to(neighbor)) == set(proposals)
        assert N.transition_mass(neighbor) == neighbor.transition_mass(N)
    assert sum(N.transition_mass(Network(row)) for row in possible) + N.transition_mass(N) == 1
    return len(local), len(possible)


def witnesses():
    tree = Network([(0,1),(1,2),(1,3),(2,4),(2,5)])
    clockwise = Move((2,5),(0,1))
    counter = Move((1,3),(2,4))
    target = tree.apply(clockwise)
    assert target is not None and target.arcs == tree.apply(counter).arcs
    assert set(tree.descriptors_to(target)) == {clockwise, counter}

    retic = Network([(0,1),(1,2),(1,6),(2,3),(2,4),(3,5),(3,6),(6,7)])
    up = Move((2,4),(1,6))
    down = Move((3,5),(1,6))
    target = retic.apply(up)
    assert target is not None and target.arcs == retic.apply(down).arcs
    assert set(retic.descriptors_to(target)) == {up, down}

    triangle = Network([(0,1),(1,2),(1,3),(2,3),(2,4),(3,5)])
    null = Move((2,4),(1,3))
    assert triangle.apply(null) is None
    assert triangle.slots(null.moving).count(None) >= 2


def quotient_check():
    def orbit(N):
        classes = defaultdict(list)
        for v in sorted(N.parents):
            kind = len(N.parents[v]), len(N.children[v])
            if kind in {(1, 2), (2, 1)}:
                classes[kind].append(v)
        groups = list(classes.values())
        sources = [v for group in groups for v in group]
        orbit_arcs = set()
        for assignment in product(*(permutations(group) for group in groups)):
            labels = dict(zip(sources, (v for group in assignment for v in group)))
            orbit_arcs.add(frozenset((labels.get(u,u), labels.get(v,v)) for u,v in N.arcs))
        return orbit_arcs

    start = Network([(0,1),(1,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,6),(5,7)])
    end = start.apply(Move((1,2),(3,4)))
    assert end is not None
    U, V = orbit(start), orbit(end)
    forward = sum(N.arcs in V for _,N in start.proposals())
    backward = sum(N.arcs in U for _,N in end.proposals())
    assert (len(U), len(V), forward, backward) == (6, 12, 8, 4)
    assert len(U) * forward == len(V) * backward


if __name__ == "__main__":
    witnesses()
    quotient_check()
    graphs, descriptors, transitions = 0, 0, 0
    for n in range(1, 5):
        for k in range(3):
            if n + k > 5:
                continue
            for N in all_networks(n, k):
                nd, nt = verify_network(N)
                graphs += 1
                descriptors += nd
                transitions += nt
    print(f"{graphs} topologically labelled networks, {descriptors} valid proposals, "
          f"{transitions} off-diagonal destinations with inverse checks")
    print("Tree rotation and reticulation rectangle attain multiplicity two; null triangle rejected")
    print("Quotient balance checked on orbits of sizes 6 and 12, with counts 8 and 4")
