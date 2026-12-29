"""Enumerate and contract graph trees independently of the leaf-assignment solver."""

from functools import cache
from itertools import combinations
from random import Random

from parents import Parents


def graph_from_input(source):
    edges = set()
    nodes = iter(range(1000))

    def attach(branch):
        if isinstance(branch, str):
            return branch
        current = next(nodes)
        for child in branch:
            edges.add(frozenset((current, attach(child))))
        return current

    attach(source)
    return frozenset(edges)


def leaf_side(graph, cut, tip):
    seen = {tip}
    frontier = [tip]
    while frontier:
        node = frontier.pop()
        for branch in graph:
            if branch != cut and node in branch:
                for child in branch - seen:
                    seen.add(child)
                    frontier.append(child)
    return frozenset(x for x in seen if isinstance(x, str))


def splits(graph, scope):
    anchor = min(scope)
    result = set()
    for branch in graph:
        side = leaf_side(graph, branch, next(iter(branch))) & scope
        other = scope - side
        if min(len(side), len(other)) >= 2:
            result.add(other if anchor in side else side)
    return frozenset(result)


def binary_trees(labels):
    first, second, third, *others = labels
    graphs = [frozenset(frozenset((0, leaf)) for leaf in (first, second, third))]
    for joint, leaf in enumerate(others, 1):
        expanded = []
        for graph in graphs:
            for branch in graph:
                additions = {frozenset((joint, node)) for node in (branch | {leaf})}
                expanded.append((graph - {branch}) | additions)
        graphs = expanded
    return graphs


def contract(graph, branches):
    labels = {x: x for edge in graph for x in edge}
    for branch in branches:
        u, v = (labels[x] for x in branch)
        labels = {node: u if belong == v else belong for node, belong in labels.items()}
    return frozenset(rewired for edge in graph
                     if len(rewired := frozenset(labels[x] for x in edge)) == 2)


@cache
def graph_trees(labels):
    scope = frozenset(labels)
    candidates = {}
    for graph in binary_trees(labels):
        internal = [e for e in graph if all(isinstance(x, int) for x in e)]
        for length in range(len(internal)+1):
            for contracted in combinations(internal, length):
                tree = contract(graph, contracted)
                candidates[splits(tree, scope)] = tree
    return candidates


@cache
def relevant_restriction(graph, scope):
    return splits(graph, scope)


def source_constraint(tree):
    if isinstance(tree, str):
        return frozenset({tree}), frozenset()
    graph = graph_from_input(tree)
    scope = frozenset(x for e in graph for x in e if isinstance(x, str))
    return scope, splits(graph, scope)


def compare(profile, labels):
    # Any unrestricted leaf is represented explicitly in the input star.
    constraints = [source_constraint(t) for t in profile]
    trees = graph_trees(tuple(labels))
    feasible = {system for system, graph in trees.items()
                if all(need <= relevant_restriction(graph, scope) for scope, need in constraints)}
    expected = {
        system for system in feasible
        if not any(splits(contract(trees[system], [edge]), frozenset(labels)) in feasible
                   for edge in trees[system] if all(isinstance(x, int) for x in edge))
    }
    solver = Parents([list(labels), *profile])
    results = frozenset(frozenset(frozenset(side) for side in solver.unrank(rank))
                        for rank in range(solver.count))
    assert results == expected and len(results) == solver.count, (profile, len(expected), solver.count)
    return solver.count


def run():
    labels = tuple('abcdefg')
    rng = Random(725)
    conflicts = [['a','b',['c','d']], ['a','c',['b','d']]]
    assert compare(conflicts, labels) == 0
    assert compare(['g', ['a','b',['c','d']]], labels) == 2**3
    for _ in range(22):
        a, b, c, d, e, f, g = rng.sample(labels, len(labels))
        compare([[a,b,c,[d,e]], [b,d,[f,g]]], labels)
        compare([[a,b,[c,[d,e]]], [b,e,f,[c,g]]], labels)
    assert compare([['1','2',['4','5']], ['3','4',['1','6']], ['5','6',['2','3']]], tuple('123456')) == 2
    assert compare([['2','1',['4','5']], ['3','4',['6','2']], ['5','6',['1','3']], ['2','5',['6','7']]], tuple('1234567')) == 2
    print('Independent graph enumeration and edge contraction agree on compatible, incompatible and multifurcating profiles.')


if __name__ == '__main__':
    run()
