"""Constructive counting reductions and an exact reference ranking oracle."""
from collections import deque
from functools import cache
from math import factorial, isqrt


def topological(parents):
    children = {v: [] for v in parents}
    left = {v: len(p) for v, p in parents.items()}
    for v, p in parents.items():
        for u in p:
            children[u].append(v)
    waiting = deque(v for v in parents if left[v] == 0)
    order = []
    while waiting:
        u = waiting.popleft()
        order.append(u)
        for v in children[u]:
            left[v] -= 1
            if left[v] == 0:
                waiting.append(v)
    return order if len(order) == len(parents) else None


def event_graph(network):
    """Contract all reticulation arcs among internal vertices, retaining strict self-loops."""
    internal = {u for p in network.values() for u in p}
    leader = {v: v for v in internal}

    def find(v):
        while v != leader[v]:
            leader[v] = leader[leader[v]]
            v = leader[v]
        return v

    for v in internal:
        if len(network[v]) > 1:
            for u in network[v]:
                leader[find(u)] = find(v)
    events = {find(v): set() for v in internal}
    for v in internal:
        if len(network[v]) == 1:
            (u,) = network[v]
            events[find(v)].add(find(u))
    return events


def subset_count(parents):
    """Reference recurrence over order ideals, valid for any finite directed graph."""
    keys = list(parents)
    bit = {v: 1 << j for j, v in enumerate(keys)}
    pred = [sum(bit[u] for u in parents[v]) for v in keys]
    full = (1 << len(keys)) - 1

    @cache
    def visit(done):
        if done == full:
            return 1
        return sum(visit(done | (1 << j)) for j, needed in enumerate(pred)
                   if not done & (1 << j) and not needed & ~done)

    return visit(0)


def incidence_network(n, edges):
    """Every value is a set of parents; the tag of a private leaf is unique."""
    nodes = {('root',): set()}
    for side in (0, 1):
        nodes['root-leaf', side] = {('root',)}
    for u in range(n):
        nodes['v', u] = {('root',)}
        for side in (0, 1):
            nodes['v-leaf', u, side] = {('v', u)}
    for e, endpoints in enumerate(edges):
        u, v = endpoints
        for side, point in enumerate((u, v)):
            if not 0 <= point < n:
                raise ValueError('graph endpoint out of range')
            nodes['gate', e, side] = {('v', point)}
            nodes['gate-leaf', e, side] = {('gate', e, side)}
        nodes['r', e] = {('gate', e, 0), ('gate', e, 1)}
        nodes['r-leaf', e] = {('r', e)}
    return nodes


def binary_realization(parents):
    """Expand a rooted DAG with incoming degree <=2 into network events.

    A split supplies two output slots. A join supplies its two gate slots;
    its reticulation receives a private leaf, as does every unused slot.
    """
    order = topological(parents)
    if not order or sum(not parents[v] for v in order) != 1:
        raise ValueError('expected a nonempty, rooted DAG')
    network, sockets = {}, {}
    for v in order:
        incoming = sorted(parents[v], key=order.index)
        if len(incoming) <= 1:
            node = ('tree', v)
            if any(not sockets[u] for u in incoming):
                raise ValueError('a source event exceeds its two output slots')
            network[node] = {sockets[u].pop() for u in incoming}
            sockets[v] = [node, node]
        elif len(incoming) == 2:
            gates = [('gate', v, side) for side in range(2)]
            for gate, u in zip(gates, incoming):
                if not sockets[u]:
                    raise ValueError('a source event exceeds its two output slots')
                network[gate] = {sockets[u].pop()}
            ret = ('r', v)
            network[ret] = set(gates)
            network['ret-leaf', v] = {ret}
            sockets[v] = gates
        else:
            raise ValueError('a binary event accepts at most two input slots')
    for v in order:
        for j, source in enumerate(sockets[v]):
            network['leaf', v, j] = {source}
    return network


def blowup(parents, p, label=None):
    """One-based chain positions, with each set of outgoing arcs given distinct ports."""
    if p < 1:
        raise ValueError('chain size must be positive')
    children = {u: [] for u in parents}
    for v, pp in parents.items():
        for u in pp:
            children[u].append(v)
    if any(len(out) > p for out in children.values()):
        raise ValueError('too few output ports')
    gadget = {(u, j): ({(u, j-1)} if j > 1 else set()) for u in parents for j in range(1, p+1)}
    for u, out in children.items():
        for j, v in enumerate(out, 1):
            port = j if label is None else label[v] + 1
            if not 1 <= port <= p:
                raise ValueError("target label exceeds available ports")
            gadget[v, 1].add((u, port))
    return gadget



def ranking_count(network):
    """An exact oracle implementation by order-ideal dynamic programming."""
    return subset_count(event_graph(network))


def recover_incidence(n, edges, oracle=ranking_count):
    """Compute an incidence extension count using only binary network ranking queries."""
    parents = {('root',): set()}
    for v in range(n):
        parents['v', v] = {('root',)}
    for e, endpoints in enumerate(edges):
        if len(endpoints) != 2 or any(not 0 <= v < n for v in endpoints):
            raise ValueError('invalid graph edge')
        parents['e', e] = {('v', v) for v in endpoints}
    order = len(parents)
    labels = {v: i for i, v in enumerate(parents)}
    value, modulus = 0, 1
    bound = factorial(order)
    for p in range(order + 2, (8 * (order + 2)) ** 2 + 1):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        network = binary_realization(blowup(parents, p, labels))
        residue = oracle(network) % p
        value += modulus * ((residue - value) * pow(modulus, -1, p) % p)
        modulus *= p
        if modulus > bound:
            return value
    raise ArithmeticError('prime product failed to exceed the factorial bound')
