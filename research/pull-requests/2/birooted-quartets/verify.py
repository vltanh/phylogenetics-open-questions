"""Independent finite checks of the reduction on ordinary unrooted tree graphs."""
from collections import defaultdict, deque
from itertools import combinations, permutations, product


def connect(tree, a, b):
    tree[a].add(b)
    tree[b].add(a)


def distances(tree, start):
    dist = {start: 0}
    todo = deque([start])
    while todo:
        current = todo.popleft()
        for child in tree[current]:
            if child not in dist:
                dist[child] = dist[current] + 1
                todo.append(child)
    return dist


def displays(dist, a, b, c, d):
    """Four-point test for ab|cd on the actual unweighted graph."""
    first = dist[a][b] + dist[c][d]
    second = dist[a][c] + dist[b][d]
    third = dist[a][d] + dist[b][c]
    return first < second == third


def generate_trees(n):
    """Deleting the last label inverts the edge subdivision, giving each tree once."""
    if n == 3:
        tree = defaultdict(set)
        for leaf in range(3):
            connect(tree, leaf, -1)
        yield tree
        return
    for tree in generate_trees(n - 1):
        for a in tree:
            for b in tree[a]:
                if a >= b:
                    continue
                extended = defaultdict(set, {key: set(val) for key, val in tree.items()})
                extended[a].remove(b)
                extended[b].remove(a)
                internal = 2 - n
                for other in (a, b, n - 1):
                    connect(extended, internal, other)
                yield extended


def check_local(n=7):
    total = 0
    for tree in generate_trees(n):
        dist = {v: distances(tree, v) for v in range(n)}
        # Twice the projected distance to x, by the three-point tree metric.
        site = {v: dist[0][v] + dist[0][1] - dist[1][v] for v in range(2, n)}
        for a, b, c in permutations(site, 3):
            left = displays(dist, 0, a, b, c)
            right = displays(dist, 1, c, a, b)
            if site[b] != site[c]:
                assert left == (site[a] < min(site[b], site[c]))
            if site[a] != site[b]:
                assert right == (site[c] > max(site[a], site[b]))
            assert (left and right) == (site[a] < site[b] < site[c])
            total += 1
    return total


def instance(edges, copies):
    for k in range(copies + 1):
        marker = ('mark', k)
        yield 'x', 'left', marker, 'right'
        yield 'y', 'right', 'left', marker
    for i in range(copies):
        for j, edge in enumerate(edges):
            for anchor in ('x', 'y'):
                start = ('mark', i + (anchor == 'x'))
                end = 'right' if anchor == 'x' else 'left'
                path = [start, ('wire', i, j, anchor, 1), ('wire', i, j, anchor, 2), end]
                for v, a, b in zip(edge, path, path[1:]):
                    yield anchor, ('vertex', i, v), a, b


def witness(n, edges, copies, color=None, extra=0):
    """color=None builds the unconditional tree. A coloring enables all short layouts."""
    assert color is None or 0 <= extra <= copies
    last = 2 * copies + 2 if color is None else extra + 2
    pos = {'left': 0, 'right': last}
    for k in range(copies + 1):
        pos['mark', k] = 2 * k + 1 if color is None else 1 + min(k, extra)
    for i in range(copies):
        for v in range(n):
            pos['vertex', i, v] = 2 * i + 2 if color is None else (0 if color[v] else last)
        for j, edge in enumerate(edges):
            for anchor in ('x', 'y'):
                is_x = anchor == 'x'
                current = pos['mark', i + is_x]
                for step, v in enumerate(edge[:2], 1):
                    if color is not None and color[v] == is_x:
                        current = last if is_x else 0
                    pos['wire', i, j, anchor, step] = current

    tree = defaultdict(set)
    serial = 0

    def join(group):
        nonlocal serial
        if len(group) == 1:
            return group[0]
        middle = len(group) // 2
        a, b = join(group[:middle]), join(group[middle:])
        serial += 1
        root = ('fork', serial)
        connect(tree, root, a)
        connect(tree, root, b)
        return root

    backbone = ['x'] + [('site', j) for j in range(last + 1)] + ['y']
    for a, b in zip(backbone, backbone[1:]):
        connect(tree, a, b)
    for j in range(last + 1):
        groups = defaultdict(list)
        for taxon, index in pos.items():
            if index == j:
                is_vertex = isinstance(taxon, tuple) and taxon[0] == 'vertex'
                groups[is_vertex].append(taxon)
        assert groups
        connect(tree, ('site', j), join([join(group) for group in groups.values()]))
    return tree, set(pos) | {'x', 'y'}


def check_witness(n, edges, copies, color=None, extra=0):
    graph, taxa = witness(n, edges, copies, color, extra)
    assert {v for v in graph if len(graph[v]) == 1} == taxa
    assert all(len(graph[v]) == 3 for v in graph if v not in taxa)
    assert len(distances(graph, 'x')) == len(graph)
    assert sum(map(len, graph.values())) == 2 * (len(graph) - 1)
    d = {v: distances(graph, v) for v in taxa}
    assert d['x']['y'] == (2 * copies + 4 if color is None else extra + 4)
    quartets = list(instance(edges, copies))
    assert len(taxa) == 5 + copies * (1 + n + 4 * len(edges))
    assert len(quartets) == len(set(quartets)) == 2 * (copies + 1) + 6 * copies * len(edges)
    for q in quartets:
        assert len(set(q)) == 4 and len(set(q) & {'x', 'y'}) == 1
        assert displays(d, *q), q


def colorings(n, edges):
    for color in product((False, True), repeat=n):
        if all(len({color[v] for v in edge}) == 2 for edge in edges):
            yield color


def main():
    triples = check_local()
    assert triples == 945 * 60
    single = [(0, 1, 2)]
    fano = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5),
            (1, 4, 6), (2, 3, 6), (2, 4, 5)]
    assert len(set(pair for edge in fano for pair in combinations(edge, 2))) == 21
    assert not list(colorings(7, fano))
    checks = 0
    for edges, n in [(single, 3), (fano, 7)] + [(fano[:i] + fano[i+1:], 7) for i in range(7)]:
        colors = list(colorings(n, edges))
        if len(edges) != 7:
            assert colors
        for copies in (1, 3):
            check_witness(n, edges, copies)
            checks += 1
            for color in colors:
                for extra in range(copies + 1):
                    check_witness(n, edges, copies, color, extra)
                    checks += 1
    print(f'{triples:,} local checks on 945 trees; {checks} complete witnesses passed.')


if __name__ == '__main__':
    main()
