"""Assembly for a supplied reduced cut-arc hierarchy of binary networks."""

from assembly import IncompleteMarker, _check_marker, _labels, _triple, build, incoming, reconstruct, restrict


def contract_singletons(graph):
    """Replace each outermost cut arc with one descendant label by a leaf edge."""
    parents = incoming(graph)
    order = [v for v in graph if not parents[v]]
    if len(order) != 1:
        raise IncompleteMarker("expected a unique root")
    pending = {v: len(p) for v, p in parents.items()}
    for v in order:
        for w in graph[v]:
            pending[w] -= 1
            if not pending[w]:
                order.append(w)
    if len(order) != len(graph):
        raise IncompleteMarker("expected a DAG")
    many = object()
    tip = {}
    boundary = {}
    for v in reversed(order):
        if not graph[v]:
            tip[v] = v
            boundary[v] = 0
        else:
            below = {tip[u] for u in graph[v]}
            tip[v] = next(iter(below)) if len(below) == 1 else many
            if tip[v] is many:
                for u in graph[v]:
                    if tip[u] is not many:
                        boundary[tip[u]] += 1
    if len(boundary) < 2:
        raise IncompleteMarker("expected at least two labels")
    redirects = {}
    seen = set()
    for v in order:
        x = tip[v]
        if x is many or x in seen:
            continue
        # Remaining vertices with sole descendant x form a suffix in this order.
        # A unique incoming arc to the suffix is the outermost singleton cut arc.
        if boundary[x] == 1:
            parent, = parents[v]
            redirects[parent, v] = x
            seen.add(x)
        else:
            boundary[x] += len(graph[v]) - len(parents[v])
    if seen != set(boundary):
        raise IncompleteMarker("expected a pendant leaf at every label")
    root = order[0]
    result = {root: set()}
    todo = [root]
    for v in todo:
        for u in graph[v]:
            child = redirects.get((v, u), u)
            result[v].add(child)
            if child not in result:
                result[child] = set()
                todo.append(child)
    return result


def assemble_hierarchy(hierarchy, oracle):
    """Return an expanded rooted DAG and the number of trinet requests.

    An internal tuple lists the children of one simple component. Leaves are
    distinct string labels. No component has just one child.
    """
    nodes = [hierarchy]
    children = []
    for node in nodes:
        if isinstance(node, str):
            children.append(())
        elif isinstance(node, tuple) and len(node) >= 2:
            children.append(tuple(range(len(nodes), len(nodes) + len(node))))
            nodes.extend(node)
        else:
            raise ValueError("use strings and tuples of arity at least two")
    labels = _labels(v for v in nodes if isinstance(v, str))
    rep = {}
    roots = {}
    result = {}
    calls = 0

    def ask(selected):
        nonlocal calls
        query = _triple(labels, selected)
        graph = oracle(query)
        calls += 1
        if graph is None:
            raise IncompleteMarker("missing hierarchy marker")
        if len(selected) == 2:
            graph = restrict(graph, query, selected)
        local = contract_singletons(graph)
        _check_marker(local, selected)
        return local

    for i in reversed(range(len(nodes))):
        if not children[i]:
            rep[i] = roots[i] = nodes[i]
            result[nodes[i]] = set()
            continue
        child_root = {rep[j]: roots[j] for j in children[i]}
        leaves = tuple(child_root)
        rep[i] = leaves[0]
        if len(leaves) == 2:
            local = ask(frozenset(leaves))
        else:
            kind, sinks, _, words, _ = reconstruct(leaves, ask, allow_cycle=True)
            local = build(kind, sinks, words)
        root, = (v for v, p in incoming(local).items() if not p)
        roots[i] = (i, root)
        for v, below in local.items():
            if below:
                result[i, v] = {child_root[u] if u in child_root else (i, u) for u in below}
    return result, calls
