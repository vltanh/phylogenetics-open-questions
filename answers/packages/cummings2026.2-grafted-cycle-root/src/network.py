"""Locate a root in a known binary level-1 semidirected topology with long cycles."""

from collections import Counter, defaultdict

from root_edge import localize_region


def neighbors(edges):
    graph = defaultdict(list)
    for a, b in edges:
        graph[a].append(b)
        graph[b].append(a)
    return graph


def reachable(graph, start, avoid=None):
    seen = {start}
    work = [start]
    while work:
        x = work.pop()
        for y in graph[x]:
            if y != avoid and y not in seen:
                seen.add(y)
                work.append(y)
    return frozenset(seen)


def addresses(graph, piece, anchor, proxies):
    """Number edges by binary paths from an anchor leaf, recording one proxy per path."""
    edges, labels = {}, {}
    first, = graph[anchor]
    todo = [(anchor, first, ())]
    while todo:
        p, v, path = todo.pop()
        edges[path] = frozenset((p, v))
        children = [w for w in graph[v] if w != p]
        if children:
            if len(children) != 2:
                raise ValueError("a bridge piece should be binary")
            todo.extend((v, w, path+(i,)) for i, w in enumerate(children))
        else:
            labels[path] = proxies.get(v, v)
    if len(edges)+1 != len(piece):
        raise ValueError("invalid bridge component")
    return edges, labels


def probe_piece(edges, labels, measure, centroid):
    """Use a complete terminal sweep or compare two descendants at each centroid."""
    if not centroid:
        scores = {p: measure(x) for p, x in labels.items()}
        best = min(scores.values())
        cut = {p for p, s in scores.items() if s == best}
        matching = [edge for e, edge in edges.items()
                    if cut == {p for p in labels if p[:len(e)] == e}]
        if len(matching) != 1:
            raise ValueError("observations do not specify a bridge")
        return matching[0]

    representative = {}
    for p, x in labels.items():
        for j in range(len(p)+1):
            representative[p[:j]] = x
    active = set(edges)
    while len(active) > 1:
        counts = Counter(e[:j] for e in active for j in range(len(e)+1))
        limit = (len(active)+1)//2
        p = max((k for k, n in counts.items() if n > limit), key=len)
        left, right = p+(0,), p+(1,)
        a, b = measure(representative[left]), measure(representative[right])
        if a == b:
            active = {e for e in active if len(e) <= len(p) or e[:len(p)] != p}
        else:
            selected = left if a < b else right
            active = {e for e in active if e[:len(selected)] == selected}
        if not 0 < len(active) <= limit:
            raise ValueError("inconsistent branch response")
    return edges[active.pop()]


def _prepare(cycles, bridges):
    cycles = [tuple(c) for c in cycles]
    bridges = list(bridges)
    if not cycles or min(map(len, cycles)) < 5:
        raise ValueError("expected long cycles")
    tree = neighbors(bridges)
    chain = [(v, w) for c in cycles for v, w in zip(c[1:], c[2:])]
    forest = neighbors(bridges+chain)
    hybrids = {c[0] for c in cycles}
    ports = {v for c in cycles for v in c}
    taxa = {v for v in tree if len(tree[v]) == 1} - ports
    remaining = set(forest)
    tops = []
    while remaining:
        sib = reachable(forest, next(iter(remaining)))
        if not sib.intersection(hybrids):
            tops.append(sib)
        remaining.difference_update(sib)
    top, = tops

    def proxy(v, excluded=None):
        candidates = reachable(forest, v, excluded).intersection(taxa)
        if not candidates:
            raise ValueError("missing clean representative")
        return next(iter(candidates))

    live = [c for c in cycles if c[1] in top]
    return tree, top, live, proxy


def locate_network(cycles, bridges, decode, *, adaptive=True, centroid=True):
    """Return a frozenset of endpoints of the edge carrying the root.

    Each cycle is a sequence of vertices, hybrid first. Bridges are unordered
    vertex pairs. Taxa are named by the degree-one vertices. The input promise
    is a binary level-1 semidirected topology with cycles of length at least
    five and an exact decoder in the given cyclic order. Vertex names are
    hashable and distinct from None.
    """
    tree, _, live, proxy = _prepare(cycles, bridges)
    pieces, proxies = {}, {}
    for c in live:
        for i, v in enumerate(c[1:], 1):
            pieces[v] = reachable(tree, v)
            proxies[v] = proxy(c[2] if i == 1 else c[i-1], v)

    directions, panels, owner = {}, {}, {}
    for j, c in enumerate(live):
        reps = [proxy(c[0])]
        for v in c[1:]:
            owner[v] = j
            terminal = next(w for w in pieces[v] if w != v and len(tree[w]) == 1)
            reps.append(proxies.get(terminal, terminal))
        edge, data = localize_region(reps, decode, adaptive=adaptive)
        if edge is not None:
            return frozenset((c[edge], c[(edge+1) % len(c)]))
        panel, _, position, _ = data
        selected = c[panel[position]]
        directions[j] = pieces[selected]
        panels[j] = (selected, data)

    candidate = [p for p in set(directions.values())
                 if all(directions[owner[v]] == p for v in p if v in owner)]
    if len(candidate) != 1:
        raise ValueError("inconsistent cycle directions")
    piece, = candidate
    anchor, (_, sample, position, value) = next(panels[i] for i, p in directions.items()
                                                if p == piece)
    cache = {sample[position]: value}

    def measure(taxon):
        if taxon not in cache:
            changed = list(sample)
            changed[position] = taxon
            i, a = decode(tuple(changed))
            if i != position-1:
                raise ValueError("unexpected pendant position")
            cache[taxon] = a
        a = cache[taxon]
        if a is None or not 0 < a < 1:
            raise ValueError("invalid attenuation")
        return a

    edges, labels = addresses(tree, piece, anchor, proxies)
    return probe_piece(edges, labels, measure, centroid)


def locate_global(cycles, bridges, decode):
    """Search all admissible edges in at most twice the rounded-up binary logarithm.

    Uses the input convention of locate_network. At an ordinary cycle vertex
    a single panel indicates which incident branch to take. At an off-cycle
    fork two projected roots suffice, even outside the final bridge piece.
    """
    tree, top, live, proxy = _prepare(cycles, bridges)
    graph = {v: list(tree[v]) for v in top}
    ports, labels = {}, {}
    for cycle in live:
        for i, v in enumerate(cycle[1:], 1):
            ports[v] = (cycle, i)
            for j in (i-1, (i+1) % len(cycle)):
                if j == 0:
                    stub = object()
                    graph[stub] = [v]
                    graph[v].append(stub)
                    labels[stub] = cycle[0]
                else:
                    graph[v].append(cycle[j])

    # A shortest bridge path to a cycle port supplies an anchor for each fork.
    path = {v: (v, None) for v in ports}
    queue = list(ports)
    for v in queue:
        for w in tree[v]:
            if w not in path:
                path[w] = (path[v][0], v)
                queue.append(w)

    def query(v, substitute=None):
        cycle, i = ports[v]
        panel = sorted({0, 1, 2, 3, i if i > 3 else 4})
        taxa = [proxy(cycle[0])]
        for k in panel[1:]:
            u = cycle[k]
            if u == v and substitute is not None:
                taxa.append(substitute)
            else:
                w, = tree[u]
                taxa.append(proxy(w, u))
        index, value = decode(tuple(taxa))
        if index not in range(9):
            raise ValueError("invalid projected root")
        pos = panel.index(i)
        if index == pos-1:
            if value is None or not 0 < value < 1:
                raise ValueError("invalid pendant attenuation")
            return tree[v][0], value
        left = index+1 < pos if index < 4 else index-4 < pos
        return graph[v][1 if left else 2], None

    def direction(v):
        if v in ports:
            return query(v)[0]
        anchor, toward = path[v]
        x, y = (w for w in graph[v] if w != toward)
        _, a = query(anchor, proxy(x, v))
        _, b = query(anchor, proxy(y, v))
        if a is None and b is None:
            return toward
        if a is None or b is None:
            raise ValueError("the anchor port disagrees between probes")
        return toward if a == b else x if a < b else y

    leaf = next(iter(labels))
    edges, _ = addresses(graph, graph, leaf, {})
    active = set(edges)
    while len(active) > 1:
        counts = Counter(e[:j] for e in active for j in range(len(e)+1))
        limit = (len(active)+1)//2
        p = max((k for k, n in counts.items() if n > limit), key=len)
        v, = edges[p] & edges[p+(0,)]
        w = direction(v)
        if w in edges[p]:
            active = {e for e in active if len(e) <= len(p) or e[:len(p)] != p}
        else:
            side, = (p+(i,) for i in (0, 1) if w in edges[p+(i,)])
            active = {e for e in active if e[:len(side)] == side}
        if not 0 < len(active) <= limit:
            raise ValueError("inconsistent fork response")
    return frozenset(labels.get(v, v) for v in edges[active.pop()])
