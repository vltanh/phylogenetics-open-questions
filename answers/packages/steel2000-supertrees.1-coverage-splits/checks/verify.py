"""Check the compact algorithm against exhaustive split enumeration."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, permutations, product
from json import dumps
from random import Random


@dataclass
class Tree:
    neighbors: list
    leaves: dict


def tree_from_edges(edges, leaves):
    edges = tuple(edges)
    vertices = leaves.keys() | {v for edge in edges for v in edge}
    index = {vertex: i for i, vertex in enumerate(sorted(vertices))}
    neighbors = [[] for _ in index]
    for u, v in edges:
        neighbors[index[u]].append(index[v])
        neighbors[index[v]].append(index[u])
    return Tree(neighbors, {index[v]: label for v, label in leaves.items()})


def hierarchy(order, intervals):
    """Build the unrooted hierarchy, suppressing a degree-two central vertex."""
    nodes = sum(len(group) for group in order)
    starts = defaultdict(list)
    for class_index, low, high in intervals:
        starts[class_index, low].append(high)
    edges = []
    leaves = {}
    next_leaf = 0
    for class_index, labels in enumerate(order):
        stack = [(len(labels), 0)]
        for rank, label in enumerate(labels):
            while stack[-1][0] < rank:
                stack.pop()
            for high in sorted(starts[class_index, rank], reverse=True):
                nodes += 1
                edges.append((stack[-1][1], nodes))
                stack.append((high, nodes))
            next_leaf += 1
            leaves[next_leaf] = label
            edges.append((stack[-1][1], next_leaf))
    neighbors = [v for u, v in edges if u == 0]
    if len(neighbors) <= 2:
        edges = [(u, v) for u, v in edges if u != 0]
        if len(neighbors) == 2:
            edges.append(tuple(neighbors))
    return tree_from_edges(edges, leaves)


def layout(tree):
    root = next(iter(tree.leaves))
    parent = {root: None}
    ordered = []
    stack = [root]
    while stack:
        node = stack.pop()
        ordered.append(node)
        for child in tree.neighbors[node]:
            if child != parent[node]:
                parent[child] = node
                stack.append(child)
    return ordered, parent


def join(left, right):
    if left is None:
        return right
    if right is None:
        return left
    index, count, low, high = left
    if index == -1 or index != right[0]:
        return (-1, 0, 0, 0)
    return index, count + right[1], min(low, right[2]), max(high, right[3])


def edge_summaries(tree, ordered, parent, cohort, ranks):
    own = {v: (cohort[label], 1, ranks[label], ranks[label])
           for v, label in tree.leaves.items()}
    below = {}
    for node in reversed(ordered):
        value = own.get(node)
        for child in tree.neighbors[node]:
            if parent.get(child) == node:
                value = join(value, below[child])
        below[node] = value
    outside = {ordered[0]: None}
    for node in ordered:
        children = [v for v in tree.neighbors[node] if parent.get(v) == node]
        leading = [join(own.get(node), outside[node])]
        for child in children:
            leading.append(join(leading[-1], below[child]))
        trailing = None
        for offset in reversed(range(len(children))):
            child = children[offset]
            outside[child] = join(leading[offset], trailing)
            trailing = join(below[child], trailing)
            yield below[child]
            yield outside[child]


def coverage_supertree(profile):
    if not profile:
        raise ValueError("Supply at least one source tree")
    signatures = defaultdict(list)
    for index, tree in enumerate(profile):
        for label in tree.leaves.values():
            signatures[label].append(index)
    trie = {}
    cohort_by_terminal = {}
    cohort = {}
    members = []
    for label, signature in signatures.items():
        terminal = 0
        for index in signature:
            terminal = trie.setdefault((terminal, index), len(trie) + 1)
        if terminal not in cohort_by_terminal:
            cohort_by_terminal[terminal] = len(members)
            members.append([])
        group = cohort_by_terminal[terminal]
        cohort[label] = group
        members[group].append(label)

    complete = len(members) == 1
    traversals = [layout(tree) for tree in profile]
    mixed = [0] * len(members)
    witnessed = [False] * len(members)
    references = {}
    for index, tree in enumerate(profile):
        present = {cohort[label] for label in tree.leaves.values()}
        if len(present) > 1:
            for group in present:
                mixed[group] += 1
                witnessed[group] |= len(tree.leaves) - len(members[group]) >= 2
                references.setdefault(group, index)
    chosen = defaultdict(set)
    for group, index in references.items():
        chosen[index].add(group)
    if complete:
        chosen[0].add(0)

    for index, groups in chosen.items():
        tree = profile[index]
        order = [tree.leaves[v] for v in traversals[index][0] if v in tree.leaves]
        first = cohort[order[0]]
        projected = defaultdict(list)
        for label in order:
            group = cohort[label]
            if group in groups:
                projected[group].append(label)
        if not complete and first in groups:
            prefix = next(i for i, label in enumerate(order) if cohort[label] != first)
            projected[first] = projected[first][prefix:] + projected[first][:prefix]
        for group in groups:
            members[group] = projected[group]

    ranks = {label: rank for group in members for rank, label in enumerate(group)}
    counts = Counter()
    for tree, (ordered, parent) in zip(profile, traversals):
        for group, size, low, high in edge_summaries(tree, ordered, parent, cohort, ranks):
            if group >= 0 and size >= 2 and high - low + 1 == size:
                counts[group, low, high] += 1

    accepted = []
    for (group, low, high), count in counts.items():
        size = high - low + 1
        whole_class = size == len(members[group])
        if complete:
            keep = low > 0 and size <= len(members[0]) - 2 and count == len(profile)
        elif whole_class:
            keep = witnessed[group] and count == mixed[group]
        else:
            keep = mixed[group] > 0 and count == len(signatures[members[group][0]])
        if keep:
            accepted.append((group, low, high))
    return hierarchy(members, accepted)


def labels(tree):
    return frozenset(tree.leaves.values())


def side_sets(tree):
    """List both orientations of each nontrivial split by cutting its edge."""
    whole = labels(tree)
    cuts = set()
    for u, neighbors in enumerate(tree.neighbors):
        for v in neighbors:
            if u >= v:
                continue
            seen = {u}
            stack = [v]
            side = set()
            while stack:
                node = stack.pop()
                seen.add(node)
                if node in tree.leaves:
                    side.add(tree.leaves[node])
                stack.extend(w for w in tree.neighbors[node] if w not in seen)
            if 2 <= len(side) <= len(whole) - 2:
                cuts.update((frozenset(side), whole - side))
    return cuts


def brute_splits(profile):
    sets = [labels(tree) for tree in profile]
    cuts = [side_sets(tree) for tree in profile]
    whole = frozenset.union(*sets)
    complete = all(group == whole for group in sets)
    output = set()
    for size in range(2, len(whole) - 1):
        for members in combinations(sorted(whole), size):
            side = frozenset(members)
            cohort = frozenset(x for x in whole
                               if all((x in group) == (members[0] in group) for group in sets))
            if not complete and (not side <= cohort or not any(cohort < group for group in sets)):
                continue
            informative = [i for i, group in enumerate(sets)
                           if len(side & group) >= 2 and len(group - side) >= 2]
            if informative and all(side & sets[i] in cuts[i] for i in informative):
                output.update((side, whole - side))
    return output


def quartet(a, b, c, d):
    return hierarchy([[a, b, c, d]], [(0, 0, 1)])


def relabel(tree, bijection):
    return Tree(tree.neighbors, {v: bijection[label] for v, label in tree.leaves.items()})


def random_tree(group, rng):
    order = list(group)
    rng.shuffle(order)
    intervals = []
    stack = [(0, len(order) - 1)]
    while stack:
        low, high = stack.pop()
        if low >= high:
            continue
        intervals.append((0, low, high))
        mid = rng.randrange(low, high)
        stack.extend(((low, mid), (mid + 1, high)))
    return hierarchy([order], [interval for interval in intervals[1:]
                               if rng.randrange(4)])


def main():
    taxa = range(5)
    quartets = [quartet(a, b, c, d) for a, b, c, d in combinations(taxa, 4)]
    quartets += [quartet(a, c, b, d) for a, b, c, d in combinations(taxa, 4)]
    quartets += [quartet(a, d, b, c) for a, b, c, d in combinations(taxa, 4)]
    stars = [hierarchy([list(group)], []) for group in combinations(taxa, 4)]
    checked = 0
    for pair in product(quartets + stars, repeat=2):
        result = coverage_supertree(pair)
        assert labels(result) == labels(pair[0]) | labels(pair[1])
        assert side_sets(result) == brute_splits(pair)
        checked += 1

    rng = Random(20261202)
    for _ in range(1600):
        n = rng.randint(1, 9)
        taxa = list(range(n))
        profile = [
            random_tree(rng.sample(taxa, rng.randint(1, n)), rng)
            for _ in range(rng.randint(1, 8))
        ]
        expected = brute_splits(profile)
        result = coverage_supertree(profile)
        assert labels(result) == frozenset.union(*(labels(tree) for tree in profile))
        assert side_sets(result) == expected
        rng.shuffle(profile)
        assert side_sets(coverage_supertree(profile)) == expected
        renamed = taxa.copy()
        rng.shuffle(renamed)
        bijection = dict(zip(taxa, renamed))
        got = side_sets(coverage_supertree([relabel(tree, bijection) for tree in profile]))
        assert got == {frozenset(bijection[x] for x in cut) for cut in expected}

    steel_profile = [quartet(1, 2, 4, 5), quartet(3, 4, 1, 6), quartet(5, 6, 2, 3)]
    assert all(not side_sets(coverage_supertree(profile))
               for profile in permutations(steel_profile))

    # A proper pure side survives although its entire coverage class is not a side.
    cut = frozenset((0, 1))
    profile = [hierarchy([[0, 1, 2, 3, 4]], [(0, 0, 1), (0, 2, 3)]),
               hierarchy([[1, 0, 2, 5, 6]], [(0, 0, 1), (0, 2, 3)])]
    assert cut in side_sets(coverage_supertree(profile))
    assert frozenset((0, 1, 2)) not in side_sets(coverage_supertree(profile))

    r, m = 501, 120
    shared = list(range(r))
    profile = [
        hierarchy([shared + [r + 2 * i, r + 2 * i + 1]],
                  [(0, 0, high) for high in range(1, r)])
        for i in range(m)
    ]
    result = coverage_supertree(profile)
    assert len(labels(result)) == r + 2 * m
    internal = sum(len(neighbors) for neighbors in result.neighbors) // 2 - len(result.leaves)
    assert internal == r + m - 1
    print(dumps({
        "exhaustive_ordered_quartet_or_star_pairs": checked,
        "seeded_random_profiles": 1600,
        "steel_source_permutations": 6,
        "patchy_large_example": {
            "input_trees": m, "taxa_per_input": r + 2, "union_taxa": r + 2 * m,
            "retained_splits": internal,
        },
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
