"""Obstructions to sharing a bounded face, and exact tests through two faces."""

from itertools import combinations


def crosses(e, p):
    a, b = e
    x, y = p
    return a < x < b < y or x < a < y < b


def incident(e, p):
    return bool(set(e).intersection(p)) or crosses(e, p)


def conflict(pair, other):
    return any(not incident(e, p) for e in pair for p in other)


def components(support):
    remaining = set(support)
    while remaining:
        part = [remaining.pop()]
        for edge in part:
            linked = {x for x in remaining if crosses(x, edge)}
            remaining -= linked
            part.extend(linked)
        if len(part) > 1:
            yield tuple(sorted(part))


def graph(component):
    events = [pair for pair in combinations(component, 2) if crosses(*pair)]
    links = {p: set() for p in events}
    for a, b in combinations(events, 2):
        if conflict(a, b):
            links[a].add(b)
            links[b].add(a)
    return links


def paint(links):
    seen = {}
    for p in links:
        if p in seen:
            continue
        seen[p] = 0
        pending = [p]
        for x in pending:
            for y in links[x]:
                if y not in seen:
                    seen[y] = 1 - seen[x]
                    pending.append(y)
                elif seen[y] == seen[x]:
                    return None
    return seen


def bounds(support):
    low = high = 0
    for component in components(support):
        links = graph(component)
        colors = paint(links)
        if colors is not None:
            low += len(set(colors.values()))
            high += len(set(colors.values()))
        else:
            complete = all(len(row) == len(links) - 1 for row in links.values())
            low += len(links) if complete else 3
            high += len(links)
    return low, high


def enlarge(component, selected):
    clique = set(selected)
    for e in component:
        if all(incident(e, f) for f in clique):
            clique.add(e)
    return clique


def hub_paths(n, component):
    """A constructive check for one crossing component in the supplied order.

    The search over sector boundaries is polynomial. A code 2i means a split at
    gap i, and 2i+1 a split strictly between i and i+1.
    """
    colors = paint(graph(component))
    if colors is None:
        return None
    if len(set(colors.values())) == 1:
        return {e: (0,) for e in component}
    left, right = (enlarge(component, {e for pair, c in colors.items()
                                      if c == value for e in pair}) for value in (0, 1))
    for a in range(2 * n):
        for width in range(1, 2 * n):
            l = {i for i in range(n) if (2 * i - a) % (2 * n) <= width}
            r = {i for i in range(n) if (2 * i - a - width) % (2 * n) <= 2 * n - width}
            if (any(not set(e) <= l for e in left - right)
                    or any(not set(e) <= r for e in right - left)):
                continue
            paths = {}
            for e in component:
                if e in left and set(e) <= l:
                    paths[e] = (0,)
                elif e in right and set(e) <= r:
                    paths[e] = (1,)
                elif e in left & right and e[0] in l - r and e[1] in r - l:
                    paths[e] = (0, 1)
                elif e in left & right and e[0] in r - l and e[1] in l - r:
                    paths[e] = (1, 0)
                else:
                    raise ValueError("Unclassified split for a proposed separation")
            return paths
    raise ValueError("No ordered sectors for a bipartite event graph")
