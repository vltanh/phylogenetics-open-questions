"""Independent finite checks of the witness graph and conservative merger."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from random import Random


def join(tree, a, b, length=1):
    tree[a][b] = tree[b][a] = length


def remove(tree, u):
    for v in list(tree[u]):
        del tree[v][u]
    del tree[u]


def clone(tree):
    return defaultdict(dict, {u: dict(neighbors) for u, neighbors in tree.items()})


def contract(tree, a, b):
    followers = dict(tree[b])
    remove(tree, b)
    for x, length in followers.items():
        if x != a:
            join(tree, a, x, length)


def path(tree, start, target):
    todo = [(start, (start,))]
    while todo:
        u, stack = todo.pop()
        if u == target:
            return stack
        todo.extend((v, stack + (v,)) for v in tree[u] if v not in stack)
    raise AssertionError('disconnected tree')


def component(tree, a, b):
    todo, seen = [a], {a, b}
    while todo:
        u = todo.pop()
        for v in tree[u]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen - {b}


def leaf_cut(tree, a, b, labels):
    return frozenset(component(tree, a, b) & labels)


def canonical(side, labels):
    return side if min(labels) in side else frozenset(labels - side)


def split_set(tree, labels):
    return {canonical(cut, labels) for u in tree for v in tree[u]
            if 1 < len(cut := leaf_cut(tree, u, v, labels)) < len(labels) - 1}


def restrict(tree, labels, suppress=True):
    tree = clone(tree)
    while todo := [u for u in tree if u not in labels and len(tree[u]) <= 1]:
        for u in todo:
            remove(tree, u)
    if suppress:
        while todo := [u for u in tree if u not in labels and len(tree[u]) == 2]:
            u = todo[0]
            a, b = tree[u]
            length = tree[u][a] + tree[u][b]
            remove(tree, u)
            join(tree, a, b, length)
    return tree


def nearest(tree, u, v, labels):
    def distance(leaf):
        vertices = path(tree, u, leaf)
        return sum(tree[a][b] for a, b in zip(vertices, vertices[1:])), leaf

    return min(leaf_cut(tree, v, u, labels), key=distance)


def witnesses(tree, labels):
    quartets = []
    edges = {tuple(sorted((u, v))) for u in tree for v in tree[u]
             if u not in labels and v not in labels}
    for u, v in sorted(edges):
        a = sorted(nearest(tree, u, w, labels) for w in tree[u] if w != v)
        b = sorted(nearest(tree, v, w, labels) for w in tree[v] if w != u)
        # A star in each representative set is a spanning tree of pairs.
        quartets.extend((a[0], x, b[0], y) for x in a[1:] for y in b[1:])
    return quartets


def displays(tree, quartet):
    a, b, c, d = quartet
    return not set(path(tree, a, b)) & set(path(tree, c, d))


def refine(tree, labels, rng, extra_ids):
    tree = clone(tree)
    while large := [u for u in tree if u not in labels and len(tree[u]) > 3]:
        u = large[0]
        a, b = rng.sample(sorted(tree[u]), 2)
        fresh = next(extra_ids)
        for v in (a, b):
            length = tree[u].pop(v)
            del tree[v][u]
            join(tree, fresh, v, length)
        join(tree, u, fresh)
    return tree


def fill_and_order(graph, order):
    graph = {u: set(neighbors) for u, neighbors in graph.items()}
    seen = set()
    cliques = []
    for v in order:
        seen.add(v)
        later = graph[v] - seen
        for a, b in combinations(later, 2):
            graph[a].add(b)
            graph[b].add(a)
        cliques.append(later | {v})
    return cliques


def align(tree, overlap, common):
    tree = clone(tree)
    edges = [(u, v) for u in tree for v in tree[u] if u < v]
    for u, v in edges:
        if v not in tree.get(u, {}):
            continue
        side = leaf_cut(tree, u, v, overlap)
        if 1 < len(side) < len(overlap) - 1 and canonical(side, overlap) not in common:
            followers = list(tree[v])
            contract(tree, u, v)
            for x in followers:
                if x != u:
                    edges.append((u, x))
    return tree


def merge_single(suffix, local, overlap, leaf, extra_ids):
    common = split_set(suffix, overlap) & split_set(local, overlap)
    suffix, local = align(suffix, overlap, common), align(local, overlap, common)
    anchor = next(iter(local[leaf]))
    local_span = restrict(local, overlap, suppress=False)
    suffix_span = restrict(suffix, overlap, suppress=False)
    if len(local_span[anchor]) > 2:
        partition = {leaf_cut(local_span, w, anchor, overlap) for w in local_span[anchor]}
        attach, = [u for u in suffix_span if
                   {leaf_cut(suffix_span, w, u, overlap) for w in suffix_span[u]} == partition]
    else:
        assert len(local_span[anchor]) == 2
        neighbor = next(iter(local_span[anchor]))
        target = canonical(leaf_cut(local_span, anchor, neighbor, overlap), overlap)
        same_path = [(u, w) for u in suffix_span for w in suffix_span[u] if u < w and
                     canonical(leaf_cut(suffix_span, u, w, overlap), overlap) == target]
        centers = {u for edge in same_path for u in edge if len(suffix_span[u]) == 2}
        if centers:
            # The center path is contracted into one conservative collision vertex.
            attach = min(centers)
            while centers - {attach}:
                neighbor = next(u for u in suffix[attach] if u in centers - {attach})
                contract(suffix, attach, neighbor)
                centers.remove(neighbor)
        else:
            a, b = same_path[0]
            attach = next(extra_ids)
            suffix[a].pop(b)
            suffix[b].pop(a)
            join(suffix, a, attach)
            join(suffix, b, attach)
    join(suffix, leaf, attach)
    return suffix


def candidate(reference, labels, rng):
    graph = {x: set() for x in labels}
    for q in witnesses(reference, labels):
        for a, b in combinations(q, 2):
            graph[a].add(b)
            graph[b].add(a)
    order = sorted(labels)
    rng.shuffle(order)
    cliques = fill_and_order(graph, order)
    assert all(len(c) >= 4 for c in cliques[:-3])
    extra_ids = iter(range(100, 10000))
    maximal = [c for c in cliques if not any(c < d for d in cliques)]
    sources = [(c, refine(restrict(reference, c), c, rng, extra_ids)) for c in maximal]

    def local(clique):
        source = next(t for c, t in sources if clique <= c)
        return restrict(source, clique)

    output = local(cliques[-4])
    for v, clique in reversed(list(zip(order, cliques))[:-4]):
        output = merge_single(output, local(clique), clique - {v}, v, extra_ids)
    return output, max(map(len, cliques))


def binary_shapes(labels):
    n = len(labels)
    start = defaultdict(dict)
    for x in range(3):
        join(start, n, x, 1 + (x % 2))
    family = [start]
    for leaf in range(3, n):
        next_family = []
        for tree in family:
            for a in tree:
                for b, length in tree[a].items():
                    if a < b:
                        new = clone(tree)
                        del new[a][b]
                        del new[b][a]
                        join(new, a, n + leaf - 2, length)
                        join(new, b, n + leaf - 2)
                        join(new, leaf, n + leaf - 2)
                        next_family.append(new)
        family = next_family
    return family


def screen():
    rng = Random(1999)
    witness_cases = merger_cases = noncomplete_mergers = 0
    for n in range(4, 8):
        labels = set(range(n))
        binary = binary_shapes(labels)
        candidates = [split_set(tree, labels) for tree in binary]
        base = binary if n <= 6 else rng.sample(binary, 35)
        for tree in base:
            internal = [(a, b) for a in tree for b in tree[a] if a < b and a >= n and b >= n]
            for k in range(len(internal)):
                for collapsed in combinations(internal, k):
                    ref = clone(tree)
                    for a, b in collapsed:
                        # Follow the surviving representatives of old endpoints.
                        if (a, b) == collapsed[0]:
                            reps = {u: u for u in tree}
                        first, second = reps[a], reps[b]
                        contract(ref, first, second)
                        reps = {u: first if v == second else v for u, v in reps.items()}
                    qs = witnesses(ref, labels)
                    required = split_set(ref, labels)
                    assert required
                    assert all(displays(tree, q) for q in qs)
                    for potential, got in zip(binary, candidates):
                        if not required <= got:
                            assert any(not displays(potential, q) for q in qs)
                    witness_cases += 1
                    for _ in range(2):
                        output, degree = candidate(ref, labels, rng)
                        assert required <= split_set(output, labels)
                        merger_cases += 1
                        noncomplete_mergers += degree < n
    print(f'Passed {witness_cases} generalized witness systems.')
    print(f'Passed {merger_cases} strict merges ({noncomplete_mergers} with a noncomplete cover).')


def sharp_check():
    aa, bb, ab, apbp, abp, apb = (Fraction(x) for x in (4, 4, 6, 6, 6, 6))
    eps = Fraction(1)
    assert aa + bb + 2 * eps == ab + apbp - 2 * eps
    assert aa + bb < min(ab + apbp, abp + apb)


if __name__ == '__main__':
    sharp_check()
    screen()
