"""Temporal orchard networks for two-colour tests on pairs and triples."""

from itertools import product

from reduction import Network


def balanced(net, tips):
    if len(tips) == 1:
        return tips[0]
    mid = len(tips) // 2
    node = net.node()
    net.arc(node, balanced(net, tips[:mid]))
    net.arc(node, balanced(net, tips[mid:]))
    return node


def orchard(n, edges, repetitions=1):
    """Return the network and vertex-to-port incidence in test order."""
    if n < 1 or repetitions < 1:
        raise ValueError("Expected positive size and repetition parameter")
    edges = [tuple(e) for e in edges]
    for edge in edges:
        if (len(edge) not in (2, 3) or len(set(edge)) != len(edge)
                or min(edge) < 0 or max(edge) >= n):
            raise ValueError("Expected distinct endpoints in range(n)")
    net = Network()
    net.ports = [[] for _ in range(n)]
    sources = [net.node() for _ in range(n)]
    scaffold = []

    def side(parent):
        tip, retic = net.node(), net.node()
        scaffold.append(tip)
        net.arc(tip, net.node(0))
        net.arc(tip, retic)
        net.arc(parent, retic)
        net.arc(retic, net.node(0))

    for state in (0, 1):
        tips = []
        for v in range(n):
            tip = net.node()
            tips.append(tip)
            net.arc(tip, net.node(state))
            net.arc(tip, sources[v])
        scaffold.append(balanced(net, tips))

    schedule = []
    end = sources.copy()
    for edge in edges * repetitions:
        for state in (0, 1):
            event = {}
            for v in edge:
                port = net.node()
                event[v] = port
                net.ports[v].append(port)
                net.arc(end[v], port)
                end[v] = port
            schedule.append((event, state))
            a, b, *rest = event.values()
            join = net.node()
            net.arc(a, join)
            net.arc(b, join)
            if rest:
                fork = net.node()
                net.arc(join, fork)
                side(fork)
                join = net.node()
                net.arc(fork, join)
                net.arc(rest[0], join)
            net.arc(join, net.node(state))
    for last in end:
        fork = net.node()
        net.arc(last, fork)
        side(fork)
        side(fork)

    balanced(net, scaffold)
    return net, schedule


def minimum(n, edges, repetitions=1):
    """Exact parsimony via Hamming distance updates for small instances."""
    scores = [0] * (1 << n)
    for edge in list(edges) * repetitions:
        for state in (0, 1):
            for v in range(n):
                step = 1 << v
                scores = [min(x, 1 + scores[mask ^ step]) for mask, x in enumerate(scores)]
            for mask in range(len(scores)):
                scores[mask] += all((mask >> v) & 1 != state for v in edge)
    return 1 + min(scores)


def static(n, edges):
    """Minimum number of monochromatic edges under a single colouring."""
    return min(sum(len({f[v] for v in edge}) == 1 for edge in edges)
               for f in product((0, 1), repeat=n))


def tests(n, clauses):
    """Literal (v, sign) uses sign 1 for negation. The last vertex is the anchor."""
    clauses = list(clauses)
    m = len(clauses)
    anchor = 2 * (n + m)
    edges = [(2 * i, 2 * i + 1) for i in range(n + m)]
    for j, clause in enumerate(clauses):
        if len(clause) != 3 or any(v not in range(n) or s not in (0, 1) for v, s in clause):
            raise ValueError("Expected three Boolean literals")
        x, y, z = (2 * v + s for v, s in clause)
        t = 2 * (n + j)
        edges.append(tuple(dict.fromkeys((x, y, t))))
        edges.append((t + 1, z, anchor))
    return anchor + 1, edges
