"""Replay grafts and score comparisons using explicit network adjacency."""

from functools import cache
from itertools import combinations, product

from layers import layers
from test_exact import verify_exact, verify_reduction
from one_transfer import candidate_scores, indexed_tree


@cache
def trees(labels):
    """Enumerate leaf-labelled binary trees with unordered children."""
    if len(labels) == 1:
        return labels
    result = []
    first, *rest = labels
    for count in range(len(rest)):
        for subset in combinations(rest, count):
            left = (first, *subset)
            right = tuple(x for x in rest if x not in subset)
            result.extend(product(trees(left), trees(right)))
    return tuple(result)


def canonical(left, right):
    def smallest(node):
        return node if isinstance(node, int) else smallest(node[0])

    return (left, right) if smallest(left) < smallest(right) else (right, left)


def graft(n, target):
    """Create the padded vertical caterpillar and target-specific HGT arcs."""
    donors, incoming, along = set(), {}, [[] for _ in range(n)]
    prescribed_orders = []

    def record(node):
        if isinstance(node, int):
            return node
        event = len(prescribed_orders)
        prescribed_orders.append(None)
        left, right = node
        donor, recipient = record(left), record(right)
        prescribed_orders[event] = donor, recipient
        return donor

    assert record(target) == 0
    for index, (donor, recipient) in enumerate(prescribed_orders):
        d, r = ("donor", index), ("recipient", index)
        assert recipient not in incoming
        incoming[recipient] = r
        donors.add((d, r))
        along[donor].append(d)
        along[recipient].append(r)

    v = ("spine", 1)
    vertical = set()
    for taxon in range(1, n):
        spine = ("spine", taxon)
        pocket = ("pocket", taxon)
        next_node = ("spine", taxon + 1) if taxon < n - 1 else along[0][0]
        vertical.update({(spine, pocket), (spine, next_node), (pocket, n + taxon - 1)})
        assert along[taxon][0] == incoming[taxon]
        vertical.add((pocket, along[taxon][0]))
    for taxon, endpoints in enumerate(along):
        vertical.update(zip(endpoints, endpoints[1:] + [taxon]))
    return v, vertical, donors


def rooted_topology(root, edges, selected):
    children = {}
    for u, v in edges:
        children.setdefault(u, []).append(v)

    def descend(u):
        if isinstance(u, int):
            return u if u in selected else None
        branches = [leaf for v in children.get(u, ()) if (leaf := descend(v)) is not None]
        if not branches:
            return None
        if len(branches) == 1:
            return branches[0]
        assert len(branches) == 2
        return canonical(*branches)

    return descend(root)


def verify_temporal(n, vertical, transfers):
    event_of_pocket = {
        u[1]: v[1]
        for u, v in vertical
        if isinstance(u, tuple) and u[0] == "pocket" and isinstance(v, tuple)
    }

    def time(node, coeval_parents):
        if isinstance(node, int):
            return 4 * n + 4
        kind, index = node
        if kind == "spine":
            return index
        if kind == "pocket":
            return 2 * n + 2 * event_of_pocket[index] - (not coeval_parents)
        return 2 * n + 2 * index

    assert all(time(u, False) < time(v, False) for u, v in vertical)
    assert all(time(u, False) == time(v, False) for u, v in transfers)
    for u, v in vertical:
        reticulation_arc = isinstance(v, tuple) and v[0] == "recipient"
        if reticulation_arc:
            assert time(u, True) == time(v, True)
        else:
            assert time(u, True) < time(v, True)
    assert all(time(u, True) == time(v, True) for u, v in transfers)


def score(tree, states):
    if isinstance(tree, int):
        return 0 if not states[tree] else 1, 0 if states[tree] else 1
    left, right = (score(child, states) for child in tree)
    return min(left[0], left[1] + 1) + min(right[0], right[1] + 1), \
        min(left[0] + 1, left[1]) + min(right[0] + 1, right[1])


def cost(tree, states):
    return min(score(tree, states))


def anchored(tree):
    return isinstance(tree, int) or tree[0] == 0


def verify_messages():
    checked = 0
    for n in range(3, 6):
        observed = set(range(n))
        for tree in trees(tuple(range(n))):
            edges, root, _ = indexed_tree(tree)
            baseline = tuple(product((0, 1), repeat=n))
            baseline_costs = tuple(cost(tree, pattern) for pattern in baseline)
            partition = [range(0, len(baseline), 2), range(1, len(baseline), 2)]
            for strict in False, True:
                for candidate, score_value in candidate_scores(tree, baseline, partition, strict):
                    if candidate is None:
                        assert score_value == sum(baseline_costs)
                        continue
                    (u, v), (parent, moved) = candidate
                    attach = ("graft", 0)
                    actual = set(edges) - {(u, v), (parent, moved)}
                    actual.update({(u, attach), (attach, v), (attach, moved)})
                    topology = rooted_topology(root, actual, observed)
                    expected = sum(
                        min(sum(baseline_costs[i] for i in block),
                            sum(cost(topology, baseline[i]) for i in block))
                        for block in partition
                    )
                    assert score_value == expected
                    checked += 1
    print(f"{checked} candidate scores checked by explicit grafts with two blocks.")


def main():
    topologies = comparisons = switchings = 0
    for n in range(2, 7):
        taxa = set(range(n))
        expanded = set(range(2 * n - 1))
        patterns = tuple(product((0, 1), repeat=n))
        for target in trees(tuple(range(n))):
            root, vertical, transfers = graft(n, target)
            verify_temporal(n, vertical, transfers)
            target_arcs = vertical | transfers
            recipient_vertices = {r for _, r in transfers}
            assert len(recipient_vertices) == len(transfers) == n - 1
            assert all(
                u not in recipient_vertices
                for u, v in target_arcs if v in recipient_vertices
            )
            keep = {(u, v) for u, v in vertical if v not in recipient_vertices} | transfers
            assert rooted_topology(root, keep, taxa) == target
            expected_base = 0
            for leaf in range(n - 1, 0, -1):
                expected_base = canonical(expected_base, leaf)
            assert rooted_topology(root, vertical, taxa) == expected_base
            topologies += 1
            if anchored(target):
                full = rooted_topology(root, keep, expanded)
                for states in patterns:
                    padded = states + (states[0],) * (n - 1)
                    assert cost(full, padded) == cost(target, states)
                    comparisons += 1
                if n <= 5:
                    for chosen in product((False, True), repeat=n - 1):
                        used = {r for _, r in transfers if chosen[r[1]]}
                        arcs = {(u, v) for u, v in vertical if v not in used}
                        arcs |= {(u, r) for u, r in transfers if r in used}
                        observed = rooted_topology(root, arcs, taxa)
                        full = rooted_topology(root, arcs, expanded)
                        for states in patterns:
                            padded = states + (states[0],) * (n - 1)
                            assert cost(observed, states) <= cost(full, padded)
                        switchings += 1
    print(f"{topologies} grafts, {comparisons} exact score agreements, "
          f"{switchings} switchings checked against all binary patterns.")


def verify_layers():
    for n in range(2, 5):
        targets = trees(tuple(range(n)))
        for tree in targets:
            for model in ("both", "coparent", "vertical"):
                root, displays = layers(tree, targets, model)
                for show, target in zip(displays, targets, strict=True):
                    assert rooted_topology(root, show, set(range(n))) == target
    print("Universal pendant layers display the specified rooted topologies.")


if __name__ == "__main__":
    main()
    verify_messages()
    verify_layers()
    verify_reduction()
    verify_exact()
