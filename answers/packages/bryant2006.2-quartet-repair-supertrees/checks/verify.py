"""Small exact checks of the quartet-loss and virtual-rooting reductions."""
from itertools import combinations, product


def connect(edges):
    graph = {}
    for x, y in edges:
        graph.setdefault(x, set()).add(y)
        graph.setdefault(y, set()).add(x)
    return graph


def edges(tree):
    return tuple((x, y) for x in sorted(tree) for y in sorted(tree[x]) if x < y)


def leaves(tree):
    return frozenset(x for x in tree if x >= 0)


def all_binary(labels):
    a, b, c, *rest = sorted(labels)
    stage = [connect([(-1, a), (-1, b), (-1, c)])]
    for rank, taxon in enumerate(rest, 2):
        fresh = -rank
        next_stage = []
        for tree in stage:
            for edge in edges(tree):
                a, b = edge
                added = [(a, fresh), (b, fresh), (fresh, taxon)]
                next_stage.append(connect([e for e in edges(tree) if e != edge] + added))
        stage = next_stage
    return stage


def restrict(tree, keep):
    adjacency = {v: ns.copy() for v, ns in tree.items()}
    while True:
        leaf = next((v for v in adjacency if v not in keep and len(adjacency[v]) <= 1), None)
        if leaf is None:
            break
        for u in adjacency[leaf]:
            adjacency[u].remove(leaf)
        del adjacency[leaf]
    for v in tuple(adjacency):
        if v not in keep and len(adjacency[v]) == 2:
            x, y = adjacency.pop(v)
            adjacency[x].remove(v)
            adjacency[y].remove(v)
            adjacency[x].add(y)
            adjacency[y].add(x)
    return adjacency


def component(tree, a, blocked):
    reached = {a}
    work = [a]
    while work:
        x = work.pop()
        for y in tree[x] - reached:
            if frozenset((x, y)) != blocked:
                reached.add(y)
                work.append(y)
    return reached


def splits(tree):
    labels = leaves(tree)
    result = {}
    for e in edges(tree):
        side = labels & component(tree, e[0], frozenset(e))
        other = labels - side
        if min(len(side), len(other)) >= 2:
            result[frozenset((side, other))] = e
    return result


def quartets(tree):
    result = set()
    for a, b in splits(tree):
        result.update(frozenset((frozenset(x), frozenset(y)))
                      for x, y in product(combinations(a, 2), combinations(b, 2)))
    return result


def support(q):
    return frozenset.union(*q)


def central_edges(tree, quartet):
    x, y = quartet
    return {e for (a, b), e in splits(tree).items()
            if (x <= a and y <= b) or (x <= b and y <= a)}


def contract(tree, edge):
    a, b = edge
    return connect([(a if x == b else x, a if y == b else y)
                    for x, y in edges(tree) if (x, y) != edge])


def virtual_copies(tree, marked):
    for deletions in product(*[tuple(support(q)) for q in marked]):
        keep = leaves(tree) - frozenset(deletions)
        if len(keep) >= 4:
            yield restrict(tree, keep)


def tree_rootings(tree):
    return [(None, v) for v in tree if v < 0] + [(e, e[0]) for e in edges(tree)]


def triples_at(tree, retained, rooting):
    root_edge, position = rooting
    result = set()
    for edge in edges(tree):
        side = component(tree, edge[0], frozenset(edge))
        a, b = retained & side, retained - side
        if root_edge == edge or position not in side:
            result.update((frozenset(pair), z) for pair, z in product(combinations(a, 2), b))
        if root_edge == edge or position in side:
            result.update((frozenset(pair), z) for pair, z in product(combinations(b, 2), a))
    return frozenset(result)


def build(labels, triples):
    if len(labels) <= 2:
        return True
    graph = {v: set() for v in labels}
    for pair, out in triples:
        if pair <= labels and out in labels:
            x, y = pair
            graph[x].add(y)
            graph[y].add(x)
    pending = set(labels)
    while pending:
        a = next(iter(pending))
        group = component(graph, a, frozenset())
        if group == labels or not build(group, triples):
            return False
        pending -= group
    return True


def compatible_by_roots(profile):
    labels = frozenset.union(*(leaves(tree) for tree in profile))
    options = [set(triples_at(t, leaves(t), r) for r in tree_rootings(t)) for t in profile]
    for selected in product(*options):
        if build(labels, frozenset.union(*selected)):
            return True
    return False


def main():
    trees = all_binary(range(5))
    loss_checks = 0
    for source, target in product(trees, repeat=2):
        lost_splits = set(splits(source)) - set(splits(target))
        lost_quartets = quartets(source) - quartets(target)
        for s in lost_splits:
            e = splits(source)[s]
            assert any(central_edges(source, q) == {e} for q in lost_quartets)
            loss_checks += 1

    # A genuinely overlapping profile, with two differently resolved copies.
    inputs = [all_binary([0, 1, 2, 3, 4])[0],
              all_binary([0, 1, 2, 3, 4])[4],
              all_binary([0, 1, 2, 3, 5])[3]]
    expected_components = [{v - 10*i for v in t if v < 0}
                           for i, t in enumerate(inputs)]
    full = connect([(x if x >= 0 else x-10*i, y if y >= 0 else y-10*i)
                    for i, t in enumerate(inputs) for x, y in edges(t)])
    internal = {v: {u for u in ns if u < 0} for v, ns in full.items() if v < 0}
    for i, interior in enumerate(expected_components):
        assert component(internal, next(iter(interior)), frozenset()) == interior
        assert {u for v in interior for u in full[v] if u >= 0} == leaves(inputs[i])
    targets = [quartets(t) for t in all_binary(range(6))]
    observations = [(i, q) for i, t in enumerate(inputs) for q in quartets(t)]
    totals = [sum(q not in target for _, q in observations) for target in targets]
    assert min(totals) > 0
    repair_checks = 0
    root_checks = 0
    copy_cache = {}
    def signature(tree):
        key = edges(tree)
        if key not in copy_cache:
            copy_cache[key] = quartets(tree)
        return copy_cache[key]

    for b in range(3):
        for marked in combinations(observations, b):
            virtual = []
            for i, tree in enumerate(inputs):
                marks = [q for j, q in marked if j == i]
                copies = list(virtual_copies(tree, marks))
                retained = quartets(tree) - set(marks)
                assert set().union(*(signature(copy) for copy in copies)) == retained
                virtual.extend(copies)
            kept = {q for i, q in observations if (i, q) not in marked}
            ref = any(kept <= target for target in targets)
            demands = tuple(signature(copy) for copy in virtual)
            assert ref == any(all(q <= target for q in demands) for target in targets)
            if b < 2:
                assert compatible_by_roots(virtual) == ref
                root_checks += 1
            repair_checks += 1

    for i in range(len(inputs)):
        for edge in splits(inputs[i]).values():
            repaired = inputs.copy()
            repaired[i] = contract(repaired[i], edge)
            demands = set().union(*(signature(t) for t in repaired))
            assert compatible_by_roots(repaired) == any(demands <= target for target in targets)
            root_checks += 1

    print(f"Verified {loss_checks} private witnesses, {repair_checks} virtual repairs,"
          f" and {root_checks} complete root-choice checks, plus source recovery.")


if __name__ == "__main__":
    main()
