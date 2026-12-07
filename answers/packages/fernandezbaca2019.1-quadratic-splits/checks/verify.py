"""Replay deletion prefixes with exact graph and spanning-forest component counts."""

from collections import Counter, deque
from itertools import combinations
from random import Random


def edge(a, b):
    return tuple(sorted((a, b)))


def component(vertices, edges, start):
    neighbors = {v: [] for v in vertices}
    for a, b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)
    seen = {start}
    todo = deque([start])
    while todo:
        for v in neighbors[todo.popleft()]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


def partition(vertices, edges):
    todo = set(vertices)
    parts = set()
    while todo:
        part = component(vertices, edges, min(todo))
        todo.difference_update(part)
        parts.add(frozenset(part))
    return parts


def rank(vertices, edges):
    return len(edges) - len(vertices) + len(partition(vertices, edges))


def forest_path(vertices, forest, start, destination):
    neighbors = {v: [] for v in vertices}
    for a, b in forest:
        neighbors[a].append(b)
        neighbors[b].append(a)
    todo = deque([start])
    parents = {start: None}
    while destination not in parents:
        current = todo.popleft()
        for v in neighbors[current]:
            if v not in parents:
                parents[v] = current
                todo.append(v)
    path = {destination}
    while destination != start:
        destination = parents[destination]
        path.add(destination)
    return path


def spanning_forest(vertices, edges, rng):
    forest = set()
    order = sorted(edges)
    rng.shuffle(order)
    for a, b in order:
        if b not in component(vertices, forest, a):
            forest.add(edge(a, b))
    return forest


def all_initial_forests(vertices, edges):
    expected = partition(vertices, edges)
    for selected in combinations(sorted(edges), len(vertices) - len(expected)):
        if partition(vertices, selected) == expected:
            yield set(selected)


def remove_edge(vertices, edges, forest, removed, rng):
    u, v = removed
    old = component(vertices, forest, u)
    before = rank(vertices, edges)
    assert removed in forest
    forest.remove(removed)
    edges.remove(removed)
    left = component(vertices, forest, u)
    right = component(vertices, forest, v)
    assert left.isdisjoint(right) and left | right == old
    smaller = min((left, right), key=lambda side: (len(side), sorted(side)))
    candidates = sorted((a, b) for a, b in edges - forest if
                        (a in left and b in right) or (b in left and a in right))
    if candidates:
        forest.add(rng.choice(candidates))
        assert rank(vertices, edges) == before - 1
    else:
        assert rank(vertices, edges) == before
    assert partition(vertices, forest) == partition(vertices, edges)
    return smaller, bool(candidates), len(old)


def replay(vertices, edges, pending, lower, forest, rng):
    n, m, initial_rank = len(vertices), len(edges), rank(vertices, edges)
    vertices, edges, pending, forest = set(vertices), set(edges), set(pending), set(forest)
    half_charges = Counter()
    split_total = replacement_total = replacement_count = selected_total = 0
    while pending:
        on_path = pending & forest_path(vertices, forest, 'a', 'b')
        assert len(on_path) == 1
        root, = on_path
        incident = sorted(e for e in edges if root in e)
        assert len(incident) == 2
        rng.shuffle(incident)
        for index, removed in enumerate(incident):
            smaller, replaced, old_size = remove_edge(vertices, edges, forest, removed, rng)
            if index == 0:
                assert len(smaller) >= lower
                selected_total += len(smaller)
                assert replaced == (len(pending) > 1)
            else:
                assert smaller == {root} and not replaced
            if replaced:
                replacement_total += len(smaller)
                replacement_count += 1
            else:
                split_total += len(smaller)
                assert 2 * len(smaller) <= old_size
                half_charges.update(smaller)
        before = rank(vertices, edges)
        vertices.remove(root)
        pending.remove(root)
        assert rank(vertices, edges) == before
    assert (selected_total >= lower) and replacement_count <= initial_rank
    assert all(count <= n.bit_length() - 1 for count in half_charges.values())
    assert split_total == sum(half_charges.values())
    assert split_total + replacement_total <= m*(n//2)
    assert split_total + replacement_total <= n*(n.bit_length()-1) + initial_rank*(n//2)
    return selected_total


def comb(labels):
    tree = labels[0]
    for leaf in labels[1:]:
        tree = (tree, leaf)
    return tree


def leaves(tree):
    if isinstance(tree, str):
        return {tree}
    return leaves(tree[0]) | leaves(tree[1])


def restriction(tree, allowed):
    if isinstance(tree, str):
        return tree if tree in allowed else None
    left, right = (restriction(child, allowed) for child in tree)
    return (left, right) if left is not None and right is not None else left or right


def display_graph(profile):
    edges = set()
    vertices = set()
    roots = []

    def visit(tree, name):
        if isinstance(tree, str):
            vertices.add(tree)
            return tree
        vertices.add(name)
        for i, child in enumerate(tree):
            edges.add(edge(name, visit(child, name + '.' + str(i))))
        return name

    for i, tree in enumerate(profile):
        roots.append(visit(tree, f'r{i}'))
    return vertices, edges, roots


def buildnt(k):
    xs = [f'x{i}' for i in range(k)]
    left = comb(['a'] + [f'u{i}' for i in range(k)])
    right = comb(['b'] + [f'v{i}' for i in range(k)])
    profile = [('a', ('b', x)) for x in xs] + [left, right]
    compatible = (left, (right, comb(xs)))
    assert all(restriction(compatible, leaves(tree)) == tree for tree in profile)
    vertices, edges, roots = display_graph(profile)
    assert len(vertices) == 7*k+2 and len(edges) == 8*k
    assert rank(vertices, edges) == k - 1
    return vertices, edges, set(roots[:k]), 2*k+1


def ppss(k, distinct_columns=False):
    core = {'a', 'a2', 'b', 'b2'}
    extra = [f'z{i}' for i in range((k-1).bit_length())] if distinct_columns else []
    taxa = core | {'o'} | set(extra)
    matrix = {}
    middle = set()
    for kind, ones in enumerate(({'a', 'a2'}, {'a', 'b'}, {'b', 'b2'})):
        for i in range(k):
            char = f'c{kind}.{i}'
            column = {x: '1' if x in ones else '0' if x == 'o' else '?' for x in taxa}
            for bit, x in enumerate(extra):
                if i & (1 << bit):
                    column[x] = '0'
            assert list(column.values()).count('1') >= 2 and '0' in column.values()
            assert all(state == '?' or (state == '1') == (x in core) for x, state in column.items())
            matrix[char] = column
            if kind == 1:
                middle.add(char)
    vertices = taxa | set(matrix)
    edges = {edge(x, char) for char, column in matrix.items() for x, state in column.items() if state == '1'}
    zeros_in_batch = {x for x in component(vertices, edges, 'a') & taxa
                      if any(matrix[c][x] == '0' for c in matrix)}
    assert not zeros_in_batch and rank(vertices, edges) == 3*(k-1)
    assert len(edges) == 6*k and len(vertices) == 3*k + 5 + len(extra)
    if distinct_columns:
        assert len({tuple(sorted(column.items())) for column in matrix.values()}) == 3*k
    return vertices, edges, middle, k+2


def run_checks():
    for family in (buildnt, ppss):
        vertices, edges, pending, lower = family(2)
        for forest in all_initial_forests(vertices, edges):
            assert replay(vertices, edges, pending, lower, forest, Random(0)) >= 2*lower
    for k in (3, 5, 9, 17):
        for fixture in (buildnt(k), ppss(k), ppss(k, distinct_columns=True)):
            vertices, edges, pending, lower = fixture
            for seed in range(3):
                rng = Random(seed)
                forest = spanning_forest(vertices, edges, rng)
                assert replay(vertices, edges, pending, lower, forest, rng) >= k*lower
    print('BuildNT and PPSS forest traces, rank changes, and genuine-split charges passed.')


if __name__ == '__main__':
    run_checks()
