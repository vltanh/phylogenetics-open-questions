"""Exact checks for separator enumeration, grouped splits, masking and ILP counts."""

from fractions import Fraction
from itertools import combinations, permutations, product

from separators import bounds, components, edge_set, graph_neighbors, minimal, separators, subsets


def literal_separators(n, edges):
    neighbors = graph_neighbors(n, edges)
    return {frozenset(xs) for xs in subsets(range(n)) if minimal(neighbors, set(xs))}


def from_bags(bags):
    return [frozenset(j for j, bag in enumerate(bags) if i in bag)
            for i in range(max(map(max, bags)) + 1)]


def classify(graph, hulls, edges, examined):
    assert separators(graph, hulls, edges, use_fill_sets=True) == examined
    assert separators(graph, hulls, edges, use_fill_sets=False) == examined
    total, nonclique, _ = bounds(graph, hulls, edges)
    assert len(examined) <= total
    assert sum(any(not frozenset(pair) in edges for pair in combinations(s, 2))
               for s in examined) <= nonclique


def check_completions():
    presentations = [
        ([], [{0, 1, 2, 3}]),
        ([(0, 1)], [{0, 1, 2}, {1, 2, 3, 4}]),
        ([(0, 1), (1, 2)], [{0, 1, 2}, {1, 2, 3}, {2, 3, 4}]),
        ([(0, 1), (0, 2), (0, 3)], [{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {2, 5}]),
    ]
    count = 0
    for graph, bags in presentations:
        hulls = from_bags(bags)
        completion = edge_set(hulls)
        for edges in subsets(completion):
            edges = set(edges)
            classify(graph, hulls, edges, literal_separators(len(hulls), edges))
            count += 1
    return count


def tree_path(tree, start, end):
    routes = [(start, [start])]
    previous = {start}
    for vertex, path in routes:
        if vertex == end:
            return path
        for next_vertex in tree[vertex] - previous:
            routes.append((next_vertex, path + [next_vertex]))
            previous.add(next_vertex)
    raise AssertionError("input is not a tree")


def hull(tree, leaves):
    start = min(leaves)
    return frozenset(vertex for end in leaves for vertex in tree_path(tree, start, end))


def split_states(taxa, groups):
    states = []
    for color, group in enumerate(groups):
        classes = {}
        for taxon in taxa:
            label = tuple(taxon in clade for clade in group)
            classes.setdefault(label, set()).add(taxon)
        states.extend((color, frozenset(taxa)) for taxa in classes.values())
    return states


def pair_at_hull_root(tree, root, leaves):
    def common_prefix_length(a, b):
        return sum(u == v for u, v in zip(tree_path(tree, root, a), tree_path(tree, root, b)))

    return min(combinations(leaves, 2), key=lambda pair: common_prefix_length(*pair))


def check_grouping():
    tree_edges = [(0, 5), (5, 6), (5, 7), (6, 1), (6, 2), (7, 3), (7, 4)]
    tree = graph_neighbors(8, tree_edges)
    taxa = set(range(5))
    clades = list(dict.fromkeys(frozenset(t for t in taxa if node in tree_path(tree, 0, t))
                                for node in range(1, 8)))
    clade_set = set(clades)
    assert len(clades) == 7
    columns = clades[:6]
    global_pairs = sum(a < b or b < a for a, b in combinations(columns, 2))
    tested = 0
    root_defects = 0
    for size in (2, 3):
        sum_nested = 0
        for order in permutations(columns):
            groups = [order[start:start + size] for start in range(0, len(order), size)]
            nested = sum(a < b or b < a for group in groups for a, b in combinations(group, 2))
            sum_nested += nested
            states = split_states(taxa, groups)
            supports = [taxa for _, taxa in states]
            hulls = [hull(tree, support) for support in supports]
            edges = edge_set(supports)
            fill = edge_set(hulls) - edges
            exceptional = {i for i, support in enumerate(supports)
                           if 0 not in support and support not in clade_set}
            assert len(exceptional) <= nested
            root = {i for i, support in enumerate(supports) if 0 in support}
            assert all(edge & exceptional and edge <= exceptional | root for edge in fill)
            beta = sum(bool(edge & root) for edge in fill)
            root_defects += beta
            for edge in fill:
                if not edge & root:
                    continue
                root_state = next(iter(edge & root))
                shell_state = next(iter(edge & exceptional))
                a, b = pair_at_hull_root(tree, 0, supports[shell_state])
                cuts = groups[states[root_state][0]]
                assert any(a in cut and b not in cut for cut in cuts)
                assert any(b in cut and a not in cut for cut in cuts)
            assert len(set().union(*fill)) <= len(exceptional) + beta
            assert len(fill) <= len(exceptional) * (len(exceptional) - 1) // 2 + beta
            assert all(states[a][0] != states[b][0] for a, b in edge_set(hulls))
            tested += 1
        assert Fraction(sum_nested, 720) == Fraction(global_pairs * (size - 1), len(columns) - 1)
    assert root_defects > 0
    return tested


def connected_theta(r):
    u, v = 0, 1
    branches = [(2 * i + 2, 2 * i + 3) for i in range(r)]
    edges = {frozenset(edge) for a, b in branches for edge in ((u, a), (a, b), (b, v))}
    colors = {u: 0, v: 1}
    for i, (a, _) in enumerate(branches):
        colors[a] = colors[branches[(i + 1) % r][1]] = i + 2
    return u, v, branches, colors, edges


def crossing(neighbors, left, right):
    return sum(bool(component & right) for component in components(neighbors, left)) >= 2


def check_theta():
    for r in range(2, 8):
        u, v, branches, colors, edges = connected_theta(r)
        bags = [{u, a, b} for a, b in branches] + [{u, b, v} for _, b in branches]
        tree_edges = [(i, i + r) for i in range(r)] + [(r, i + r) for i in range(1, r)]
        hulls = from_bags(bags)
        assert len(edge_set(hulls) - edges) == r + 1
        assert all(colors[a] != colors[b] for a, b in edge_set(hulls))
        literal = literal_separators(len(hulls), edges)
        legal = {s for s in literal if len({colors[i] for i in s}) == len(s)}
        illegal = literal - legal
        assert len(literal) == 2**r + 2*r + 1
        assert len(illegal) == 2**r - 2
        neighbors = graph_neighbors(len(hulls), edges)
        coverage = {frozenset(s for s in legal if crossing(neighbors, t, s)) for t in illegal}
        assert len(coverage) == len(illegal)
        assert len(set.union(*(set(s) for s in coverage))) == 2*r + 1
        assert all(frozenset((u, v)) in row for row in coverage)
        assert separators(tree_edges, hulls, edges) == literal
        assert len(illegal) <= bounds(tree_edges, hulls, edges)[2]


def check_masking():
    for p in (Fraction(1, 5), Fraction(1, 2), Fraction(3, 4)):
        for support in (1, 2, 3):
            probability = 0
            for mask in product((False, True), repeat=2*support):
                if any(mask[2*i] and mask[2*i + 1] for i in range(support)):
                    continue
                retained = sum(mask)
                probability += (1 - p)**retained * p**(2*support - retained)
            assert probability == (1 - (1 - p)**2)**support
    edges = {frozenset((i, j)) for i in (0, 1) for j in (2, 3)}
    separators = literal_separators(4, edges)
    assert separators == {frozenset((0, 1)), frozenset((2, 3))}


if __name__ == "__main__":
    first = check_completions()
    second = check_grouping()
    check_theta()
    check_masking()
    print(f"{first:,} graph/completion pairs and {second:,} split groupings checked")
    print("Cyclic-color theta cases r=2 through 7, nine exact mask probabilities, and MSP1 rectangle checked")
