"""Exact finite checks for the tandem reconstruction and its reductions."""
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path


@cache
def forward(frontier, n, block, budget):
    if len(frontier) == n:
        indexed = {path: i for i, path in enumerate(frontier)}

        def tree(path):
            if path in indexed:
                return indexed[path]
            return tree(path + (0,)), tree(path + (1,))

        return frozenset({(tree(()), ())})
    if not budget:
        return frozenset()
    outcomes = set()
    for width in range(1, min(block, len(frontier), n - len(frontier)) + 1):
        for index in range(len(frontier) - width + 1):
            old = frontier[index:index + width]
            children = tuple(parent + (side,) for side in (0, 1) for parent in old)
            current = frontier[:index] + children + frontier[index + width:]
            for tree, sizes in forward(current, n, block, budget - 1):
                outcomes.add((tree, (width,) + sizes))
    return frozenset(outcomes)


@cache
def backward(frontier, block, budget):
    if len(frontier) == 1:
        return frozenset({(frontier[0], ())})
    if not budget:
        return frozenset()
    outcomes = set()
    for width in range(1, min(block, len(frontier) // 2) + 1):
        for index in range(len(frontier) - 2 * width + 1):
            parents = tuple(zip(frontier[index:index + width],
                                frontier[index + width:index + 2 * width]))
            current = frontier[:index] + parents + frontier[index + 2 * width:]
            for tree, sizes in backward(current, block, budget - 1):
                outcomes.add((tree, sizes + (width,)))
    return frozenset(outcomes)


@cache
def ordered_trees(leaves):
    if len(leaves) == 1:
        return (leaves[0],)
    return tuple((left, right) for split in range(1, len(leaves))
                 for left in ordered_trees(leaves[:split])
                 for right in ordered_trees(leaves[split:]))


def site(tree, observed, costs=((0, 1), (1, 0))):
    if isinstance(tree, int):
        return tuple(0 if state == observed[tree] else float("inf")
                     for state in range(len(costs)))
    children = tuple(site(child, observed, costs) for child in tree)
    return tuple(sum(min(row[child] + table[child] for child in range(len(row)))
                     for table in children) for row in costs)


def exhaustive_site(tree, observed, costs):
    internals = []

    def label_nodes(node):
        if isinstance(node, int):
            return node
        name = len(observed) + len(internals)
        internals.append(name)
        edges.extend((name, label_nodes(child)) for child in node)
        return name

    edges = []
    label_nodes(tree)
    return min(sum(costs[labels[parent]][labels[child]] for parent, child in edges)
               for internal in product(range(len(costs)), repeat=len(internals))
               for labels in [observed + internal])


def plug_leaves(tree, replacements):
    if isinstance(tree, int):
        return replacements[tree]
    return tuple(plug_leaves(child, replacements) for child in tree)


def gadget(i, left, right):
    low = 2 + 6 * i
    return ordered_trees(tuple(range(low, low + 3)))[left], \
        ordered_trees(tuple(range(low + 3, low + 6)))[right]


P = (0, 1, 1, 0, 0, 1)
Q = (1, 1, 0, 1, 0, 0)
NEUTRAL = (0, 0, 0, 1, 1, 1)


def reduction_columns(vertices, edges):
    n = 6 * vertices + 4
    arrays = [tuple(range(2 + 6 * i, 8 + 6 * i)) for i in range(vertices)]
    groups = [(0, 1), (n - 2, n - 1)]
    for array in arrays:
        groups.extend((array, array[:3], array[3:]))
    heavy = 1 + 2 * n * (8 * vertices + len(edges))
    columns = [(heavy, tuple(int(j in group) for j in range(n))) for group in groups]

    def column(patterns):
        return (0, 1) + tuple(bit for pattern in patterns for bit in pattern) + (0, 1)

    for i in range(vertices):
        for pattern in (P, Q):
            columns.append((4, column([pattern if i == j else NEUTRAL
                                       for j in range(vertices)])))
    for i, j in edges:
        columns.append((1, column([P if t == i else tuple(1 - x for x in P)
                                   if t == j else NEUTRAL for t in range(vertices)])))
    return columns, heavy


def reduction_check(vertices, edges, exhaustive=False):
    total_leaves = 6 * vertices + 4
    columns, heavy = reduction_columns(vertices, edges)
    cut = max(sum(bits[i] != bits[j] for i, j in edges)
              for bits in product((0, 1), repeat=vertices))
    expected = heavy * (3 * vertices + 2) + 8 * vertices * (vertices + 3)
    expected += len(edges) * (vertices + 5) - cut
    if exhaustive:
        candidate_trees = ordered_trees(tuple(range(total_leaves)))
    else:
        candidate_trees = (
            plug_leaves(backbone, [(0, 1)] + [gadget(i, *style)
                                             for i, style in enumerate(styles)]
                        + [(total_leaves - 2, total_leaves - 1)])
            for backbone in ordered_trees(tuple(range(vertices + 2)))
            for styles in product(product((0, 1), repeat=2), repeat=vertices)
        )
    optimum = min(sum(weight * min(site(tree, observed)) for weight, observed in columns)
                  for tree in candidate_trees)
    assert optimum == expected
    return {"vertices": vertices, "edges": len(edges), "max_cut": cut, "optimum": optimum}


def metric_check():
    # An abstract finite decoder for two example formula fields. The reduction
    # proof works with a decoder for all CNFs.
    clauses = {0: (((0, 1),),), 1: (((0, 1),), ((0, 0),))}
    words = list(product(range(4), clauses, product((0, 1), repeat=2)))

    def distance(x, y):
        if x == y:
            return 0
        for terminal, witness in ((x, y), (y, x)):
            tag, formula, assignment = terminal
            other_tag, other_formula, values = witness
            if tag < 3 and assignment == (0, 0) and other_tag == 3 and formula == other_formula:
                if all(any(values[i] == bit for i, bit in clause) for clause in clauses[formula]):
                    return 1
        return 2

    for x, y, z in product(words, repeat=3):
        assert distance(x, y) == distance(y, x)
        assert distance(x, z) <= distance(x, y) + distance(y, z)
    minima = []
    for formula in clauses:
        terminals = [(tag, formula, (0, 0)) for tag in range(3)]
        minima.append(min(sum(distance(center, leaf) for leaf in terminals) for center in words))
    assert minima == [3, 4]
    return minima


def verify():
    history_checks = 0
    scoring_checks = 0
    for n in range(1, 7):
        for block in range(1, n + 1):
            for budget in range(n):
                histories = forward(((),), n, block, budget)
                assert histories == backward(tuple(range(n)), block, budget)
                assert len(histories) <= (budget + 1) * 2**(budget * (budget - 1))
                history_checks += 1
        singleton_shapes = {tree for tree, _ in forward(((),), n, 1, n - 1)}
        assert singleton_shapes == set(ordered_trees(tuple(range(n))))
        for tree, _ in forward(((),), n, n, n - 1):
            for observed in ((0,) * n, tuple(j % 2 for j in range(n))):
                costs = ((0, 2), (3, 0))
                assert min(site(tree, observed, costs)) == exhaustive_site(tree, observed, costs)
                scoring_checks += 1
    crossed = forward(((),), 4, 2, 2)
    assert crossed == {(((0, 2), (1, 3)), (1, 2))}
    assert min(site(next(iter(crossed))[0], (0, 1, 0, 1))) == 1
    assert min(min(site(tree, (0, 1, 0, 1))) for tree in ordered_trees(tuple(range(4)))) == 2
    table = [[list(site(gadget(0, a, b), (0, 1) + column)) for column in (P, Q, NEUTRAL)]
             for a, b in ((1, 1), (0, 0), (1, 0), (0, 1))]
    assert table == [[[3, 2], [2, 3], [1, 1]], [[2, 3], [3, 2], [1, 1]],
                     [[3, 3], [2, 2], [1, 1]], [[2, 2], [3, 3], [1, 1]]]
    graphs = [reduction_check(1, (), exhaustive=True), reduction_check(2, ((0, 1),)),
              reduction_check(3, tuple(combinations(range(3), 2))),
              reduction_check(4, tuple(combinations(range(4), 2)))]
    return {"history_comparisons": history_checks, "site_comparisons": scoring_checks,
            "gadget_root_costs": table, "max_cut_instances": graphs,
            "formula_metric_three_leaf_optima": metric_check()}


if __name__ == "__main__":
    output = json.dumps(verify(), indent=2) + "\n"
    record = Path(__file__).with_name("results.json")
    if record.exists():
        assert record.read_text() == output
    else:
        record.write_text(output)
    print(output, end="")
