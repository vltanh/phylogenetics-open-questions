"""Exact Enredo joins from a validated occurrence-level graph snapshot."""

from dataclasses import dataclass

Port = tuple[str, bool]
Endpoint = tuple[int, bool]


@dataclass(frozen=True)
class Bundle:
    left: Port
    right: Port
    rows: tuple[tuple[str, str], ...]

    def view(self, flipped: bool):
        if not flipped:
            return self
        return Bundle(self.right, self.left, tuple((b, a) for a, b in self.rows))


@dataclass(frozen=True)
class Join:
    left: "Join | Endpoint"
    right: "Join | Endpoint"


def opposite(port: Port) -> Port:
    return port[0], not port[1]


def compatible_components(bundles: list[Bundle]):
    lookup = {}
    keys = {}
    occupied = set()
    for index, bundle in enumerate(bundles):
        if not bundle.rows:
            raise ValueError("every bundle needs an adjacency occurrence")
        for side, port in enumerate((bundle.left, bundle.right)):
            copies = frozenset(row[side] for row in bundle.rows)
            incidents = {(port, copy) for copy in copies}
            if len(copies) != len(bundle.rows) or occupied & incidents:
                raise ValueError("a physical anchor end has more than one adjacency")
            occupied.update(incidents)
            endpoint = index, bool(side)
            lookup[(port, copies)] = endpoint
            keys[endpoint] = (port, copies)
    mates = {
        endpoint: lookup.get((opposite(port), copies))
        for endpoint, (port, copies) in keys.items()
    }
    unseen = set(range(len(bundles)))
    # Start with free ends, so the remaining components are cycles.
    starts = [e for e in keys if mates[e] is None] + list(keys)
    for start in starts:
        if start[0] not in unseen:
            continue
        walk = []
        endpoint = start
        while endpoint is not None and endpoint[0] in unseen:
            index, flipped = endpoint
            unseen.remove(index)
            walk.append(endpoint)
            endpoint = mates[index, not flipped]
        if endpoint not in (None, start):
            raise AssertionError("compatibility mates must be symmetric")
        yield walk, endpoint is not None


def _legal_ports(left: Port, before: Port, after: Port, right: Port) -> bool:
    return len({left, before, after, right}) == 4


def _plans(bundles: list[Bundle], walk: list[Endpoint], circular: bool) -> list:
    size = len(walk)
    views = [bundles[index].view(flipped) for index, flipped in walk]
    ports = {port for view in views for port in (view.left, view.right)}
    if len(ports) == 2 * size:
        def balanced(i: int, j: int):
            if i == j:
                return walk[i]
            k = (i + j) // 2
            return Join(balanced(i, k), balanced(k + 1, j))

        return [balanced(0, size - 1)]
    if circular:
        walk = walk + walk
        views = views + views
    count = len(walk)
    # Feasible interval [i,j] stores its first legal final split, or a leaf.
    split = {(i, i): None for i in range(count)}
    for width in range(2, size + 1):
        for i in range(count - width + 1):
            j = i + width - 1
            for k in range(i, j):
                if ((i, k) in split and (k + 1, j) in split
                        and _legal_ports(views[i].left, views[k].right, views[k + 1].left, views[j].right)):
                    split[i, j] = k
                    break

    def witness(i: int, j: int):
        pending = [(i, j, False)]
        trees = []
        while pending:
            start, stop, visited = pending.pop()
            k = split[start, stop]
            if k is None:
                trees.append(walk[start])
            elif visited:
                right = trees.pop()
                trees.append(Join(trees.pop(), right))
            else:
                pending.extend(((start, stop, True), (k + 1, stop, False), (start, k, False)))
        return trees[0]

    def partition(start: int):
        stop = start + size
        costs = {start: 0}
        previous = {}
        for j in range(start + 1, stop + 1):
            costs[j], previous[j] = min(
                (costs[i] + 1, i)
                for i in range(start, j) if (i, j - 1) in split
            )
        return costs[stop], previous

    # Circular partitions always leave at least one original boundary. Try
    # placing the cut there and use the same linear recurrence.
    starts = range(size) if circular else range(1)
    alternatives = ((partition(start), start) for start in starts)
    (_, previous), start = min(alternatives, key=lambda item: (item[0][0], item[1]))
    output = []
    end = start + size
    while end > start:
        first = previous[end]
        output.append(witness(first, end - 1))
        end = first
    return list(reversed(output))


def minimum_join_plans(bundles: list[Bundle]) -> list:
    """Return join trees for a minimum-size reachable exact-join graph."""
    return [
        tree
        for walk, circular in compatible_components(bundles)
        for tree in _plans(bundles, walk, circular)
    ]


def evaluate(bundles: list[Bundle], tree) -> Bundle:
    """Compose the occurrence-level bijections along a returned join tree."""
    if not isinstance(tree, Join):
        index, flipped = tree
        return bundles[index].view(flipped)
    left = evaluate(bundles, tree.left)
    right = evaluate(bundles, tree.right)
    outgoing = dict(right.rows)
    if (opposite(left.right) != right.left or len(outgoing) != len(right.rows)
            or {copy for _, copy in left.rows} != set(outgoing)
            or not _legal_ports(left.left, left.right, right.left, right.right)):
        raise ValueError("illegal Enredo join")
    return Bundle(left.left, right.right, tuple((p, outgoing[q]) for p, q in left.rows))


def is_subsequence(word: tuple, template: tuple) -> bool:
    "Test whether deleting letters from the template can produce the word."
    letters = iter(template)
    return all(any(letter == candidate for candidate in letters) for letter in word)


def deletion_only_candidates(words: list[tuple]) -> tuple[tuple, ...]:
    """Exact candidate templates under observed, distinct antichain exemplars."""
    unique = sorted(set(words))
    maximal = [
        word for word in unique
        if not any(len(word) < len(other) and is_subsequence(word, other) for other in unique)
    ]
    return tuple(tuple(template for template in maximal if is_subsequence(word, template))
                 for word in words)
