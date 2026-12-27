"""Constructive extraction of hidden unary words and ordinary local records."""

from itertools import combinations

from gall_coverage import induced, predecessors
from guide import canonical


def _descendants(u, graph):
    vertices = {u}
    queue = [u]
    for v in queue:
        for child in graph[v] - vertices:
            vertices.add(child)
            queue.append(child)
    return vertices


def stem(network, mask):
    """Normalize entry-to-mask paths while retaining any unary blobs."""
    root, graph = network
    marker = object()
    new_root, outside = object(), ("leaf", marker)
    adj = {**graph, new_root: {root, outside}, outside: set()}
    _, projected = induced(new_root, adj, tuple(mask)+(marker,))
    child, = projected.pop(new_root) - {outside}
    projected.pop(outside)
    return child, projected


def _cuts(root, graph, x):
    """Cut arcs whose descendant label set is {x}, from top to bottom."""
    prev = predecessors(graph)
    leaf = ("leaf", x)
    cuts = []
    for u in graph:
        if u == root:
            continue
        below = _descendants(u, graph)
        if leaf not in below or any(not graph[v] and v != leaf for v in below):
            continue
        entering = [(p, v) for v in below for p in prev[v] - below]
        if len(entering) == 1:
            cuts.append((*entering[0], below))
    cuts.sort(key=lambda item: -len(item[2]))
    if all(graph[v] or v == leaf for v in graph):
        cuts.insert(0, (None, root, set(graph)))
    return cuts


def terminal(network, x):
    """Word of unary blobs above x, with each letter canonically labelled."""
    root, graph = network
    cuts = _cuts(root, graph, x)
    out = []
    for (_, entry, upper), (end, _, lower) in zip(cuts, cuts[1:]):
        internal = upper - lower
        part = {u: graph[u] & internal for u in internal}
        exit_leaf = ("leaf", 0)
        part[end].add(exit_leaf)
        part[exit_leaf] = set()
        out.append(canonical(entry, part))
    return tuple(out)


def _strip(network, words, ports):
    """Remove certified terminal words and replace the leaves by their ports."""
    root, graph = network
    graph = {v: set(ch) for v, ch in graph.items()}
    for x in ports:
        count = len(words[x])
        cuts = _cuts(root, graph, x)
        end, _, below = cuts[-count-1]
        for u in below:
            del graph[u]
        graph[end] -= below
        # A fresh vertex avoids collisions between taxon and port names.
        graph[end].add(ports[x])
        graph[ports[x]] = set()
    names = {token: ("leaf", token[1]) for token in ports.values()}
    return canonical(root, {names.get(u, u): {names.get(v, v) for v in children}
                            for u, children in graph.items()})


def _cancel(word, tail):
    start = len(word) - len(tail)
    if start < 0 or word[start:] != tail:
        raise ValueError("inconsistent path suffix")
    return word[:start]


def extract(guide, observations):
    """Recover the ordinary mask table and hidden edge words at each vertex.

    The guide is a nested tuple of children. Observations are (selected
    labels, rooted graph) pairs from one true expansion with covered
    sibling pairs. The output is indexed by paths of child indices.
    """
    data = [(frozenset(Y), graph) for Y, graph in observations]
    table = {}

    def visit(vertex, path):
        if not isinstance(vertex, tuple):
            return {vertex: ()}
        children = [visit(v, path+(i,)) for i, v in enumerate(vertex)]
        d = len(children)
        if d < 2:
            raise ValueError("a compressed guide has no unary nodes")
        ends = [[] for _ in children]
        paths = [[] for _ in children]
        for p, q in combinations(range(d), 2):
            for Y, graph in data:
                if Y.intersection(children[p]) and Y.intersection(children[q]):
                    x = next(z for z in children[p] if z in Y)
                    y = next(z for z in children[q] if z in Y)
                    pair = induced(*graph, (x, y))
                    for i, a in ((p, x), (q, y)):
                        suffix = children[i][a]
                        ends[i].append(_cancel(terminal(pair, a), suffix))
                        whole = terminal(stem(pair, [a]), a)
                        paths[i].append(_cancel(whole, suffix))
                    break
            else:
                raise ValueError("uncovered sibling pair")
        chains = [min(ws, key=len) for ws in ends]
        one_leaf = [max((_cancel(w, chains[i]) for w in ws), key=len)
                    for i, ws in enumerate(paths)]
        suffixes = {x: chains[i]+tail for i, child in enumerate(children)
                    for x, tail in child.items()}
        records = {}
        fresh = object()
        for Y, graph in data:
            reps = {next(x for x in child if x in Y): (fresh, i)
                    for i, child in enumerate(children) if Y.intersection(child)}
            if len(reps) < 2:
                continue
            mask = frozenset(token[1] for token in reps.values())
            record = _strip(induced(*graph, reps), suffixes, reps)
            if records.setdefault(mask, record) != record:
                raise ValueError("inconsistent local records")
        table[path] = (tuple(chains), records)
        return {x: one_leaf[i]+suffixes[x] for i, child in enumerate(children) for x in child}

    visit(guide, ())
    return table
