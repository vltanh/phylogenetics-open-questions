"""Coloring representation of explicit cherry-picking covers on binary trees."""

from collections import defaultdict, deque


class BinaryTree:
    """Store vertices in postorder. A pair denotes a fork and every other value a leaf."""

    def __init__(self, tree):
        self.nodes = []
        self.labels = set()

        roots = []
        stack = [(tree, False)]
        while stack:
            clade, expanded = stack.pop()
            if expanded:
                right, left = roots.pop(), roots.pop()
                value = (left, right)
            elif isinstance(clade, tuple):
                left, right = clade
                stack.extend(((clade, True), (right, False), (left, False)))
                continue
            else:
                if clade in self.labels:
                    raise ValueError("duplicate reference leaf")
                self.labels.add(clade)
                value = clade
            roots.append(len(self.nodes))
            self.nodes.append(value)

    def requirements(self, target, *, survival=False):
        """Map internal vertex indices to the forced winner-side bits."""
        retained = frozenset(target)
        if not retained or not retained <= self.labels:
            raise ValueError("target must be a nonempty subset of the leaves")

        occupied = []
        for value in self.nodes:
            if isinstance(value, tuple):
                a, b = value
                occupied.append(occupied[a] or occupied[b])
            else:
                occupied.append(value in retained)

        pending = [(len(self.nodes) - 1, survival)]
        demanded = {}
        while pending:
            v, survive = pending.pop()
            value = self.nodes[v]
            if not isinstance(value, tuple):
                continue
            a, b = value
            if occupied[a] and occupied[b]:
                pending.extend(((a, True), (b, True)))
            else:
                right = occupied[b]
                if survive:
                    demanded[v] = right
                pending.append((b if right else a, survive))
        return demanded

    def sequence(self, orientation):
        """Complete the partial orientation with left wins and return a valid CPS."""
        remaining, moves = [], []
        for v, value in enumerate(self.nodes):
            if not isinstance(value, tuple):
                remaining.append(value)
                continue
            a, b = value
            x, y = remaining[a], remaining[b]
            if not orientation.get(v, False):
                x, y = y, x
            moves.append((x, y))
            remaining.append(y)
        return tuple(moves), remaining[-1]


def buckets(profiles):
    grouped = defaultdict(lambda: ([], []))
    for i, partial in enumerate(profiles):
        for vertex, direction in partial.items():
            grouped[vertex][direction].append(i)
    return grouped.values()


def conflicts(profiles):
    """Materialize the conflict graph, excluding repeated occurrence of edges."""
    return {(min(i, j), max(i, j))
            for left, right in buckets(profiles)
            for i in left for j in right}


def two_colors(profiles):
    """Return a proper 0/1 coloring or None, using a sparse constraint graph."""
    neighbors = [[] for _ in profiles]

    def link(i, j):
        neighbors[i].append(j)
        neighbors[j].append(i)

    for left, right in buckets(profiles):
        if left and right:
            for i in left:
                link(i, right[0])
            for j in right[1:]:
                link(left[0], j)

    color = [None] * len(profiles)
    for start in range(len(profiles)):
        if color[start] is not None:
            continue
        color[start] = 0
        pending = deque([start])
        while pending:
            v = pending.popleft()
            other = 1 - color[v]
            for w in neighbors[v]:
                if color[w] is None:
                    color[w] = other
                    pending.append(w)
                elif color[w] != other:
                    return None
    return color


def portfolio(tree, profiles, coloring):
    """Construct a cover from any proper coloring of the target conflict graph."""
    if len(profiles) != len(coloring):
        raise ValueError("one color is needed per target")
    by_color = defaultdict(dict)
    for partial, color in zip(profiles, coloring, strict=True):
        orientation = by_color[color]
        for vertex, direction in partial.items():
            if vertex in orientation and orientation[vertex] != direction:
                raise ValueError("same-color demands conflict")
            orientation[vertex] = direction
    return tuple(tree.sequence(orientation)[0] for orientation in by_color.values())


def graph_instance(vertices, edges, *, perfect=False):
    """Reduce ordinary graph coloring to an explicit family of subtree requests."""
    vertices = set(vertices)
    edges = sorted({tuple(sorted(edge)) for edge in edges})
    if any(u == v or not {u, v} <= vertices for u, v in edges):
        raise ValueError("expected a simple graph on the given vertices")
    if not perfect:
        tree = 0
        requested = {v: {0} for v in vertices}
        for j, (u, v) in reversed(tuple(enumerate(edges))):
            left, right = 2 * j + 1, 2 * j + 2
            tree = ((left, right), tree)
            requested[u].add(left)
            requested[v].add(right)
    else:
        count = 1
        while count < len(edges):
            count *= 2
        anchors = {4 * j for j in range(count)}
        requested = {v: set(anchors) for v in vertices}
        level = [((4*j, 4*j+1), (4*j+2, 4*j+3)) for j in range(count)]
        for j, (u, v) in enumerate(edges):
            requested[u].add(4*j+2)
            requested[v].add(4*j+3)
        while len(level) > 1:
            level = list(zip(level[::2], level[1::2], strict=True))
        tree = level[0]
    return tree, tuple(frozenset(requested[v]) for v in sorted(vertices))


def minimum_coloring(profiles):
    """Find a smallest coloring. The search can take exponential time."""
    small = two_colors(profiles)
    if small is not None:
        return small
    adjacent = [set() for _ in profiles]
    for i, j in conflicts(profiles):
        adjacent[i].add(j)
        adjacent[j].add(i)
    order = sorted(range(len(profiles)), key=lambda i: -len(adjacent[i]))
    for budget in range(3, len(profiles) + 1):
        # Try colors in order of first use to avoid color-permuted copies.
        stack = [((), 0)]
        while stack:
            used, count = stack.pop()
            if len(used) == len(order):
                return [c for _, c in sorted(zip(order, used, strict=True))]
            banned = {c for j, c in zip(order, used)
                      if j in adjacent[order[len(used)]]}
            for c in reversed(range(min(count + 1, budget))):
                if c not in banned:
                    stack.append((used + (c,), max(count, c + 1)))
    raise AssertionError("every profile has a distinct color available")


def _graph(n, edges):
    if not isinstance(n, int) or n < 0:
        raise ValueError("expected a nonnegative vertex count")
    pairs = sorted({tuple(sorted(edge)) for edge in edges})
    if any(not (isinstance(u, int) and isinstance(v, int) and 0 <= u < v < n)
           for u, v in pairs):
        raise ValueError("expected edges between distinct vertices in range(n)")
    return pairs


def triple_instance(n, edges):
    """Realize the arc graph of the symmetric orientation by anchored triples."""
    tree = 0
    for i in reversed(range(n)):
        tree = ((2 * i + 1, 2 * i + 2), tree)
    requests = {}
    for u, v in _graph(n, edges):
        for i, j in ((u, v), (v, u)):
            requests[i, j] = frozenset((0, 2*i + 1, 2*j + 2))
    return tree, requests


def _code(u, v):
    # Lean's Nat.pair followed by a shift that reserves zero.
    return (v*v + u if u < v else u*u + u + v) + 1


def survival_instance(n, edges):
    """Replace each undirected edge by a path with two fresh internal vertices."""
    tree = 0
    for i in range(n):
        block = _code(i, 0)
        for j in range(n):
            block = (_code(i, j + 1), block)
        tree = block, tree
    requests = []
    for u, v in _graph(n, edges):
        a, b = _code(u, v + 1), _code(v, u + 1)
        requests.extend((frozenset((_code(u, 0), a)), frozenset((a, b)),
                         frozenset((_code(v, 0), b))))
    return tree, tuple(requests)
