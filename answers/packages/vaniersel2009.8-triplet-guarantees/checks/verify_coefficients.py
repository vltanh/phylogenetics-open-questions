"""Compare generator coefficients with postorder clades in literal switchings."""

from collections import Counter, defaultdict
from itertools import combinations, product

from generators import coefficients, generators


def literal_bonus(arcs, sinks, positions):
    expanded = []
    for side, (source, target) in enumerate(arcs):
        forks = [('fork', i) for i, position in enumerate(positions) if position == side]
        path = [source, *forks, target]
        expanded.extend(zip(path, path[1:]))
    for i, side in enumerate(positions):
        source = ('fork', i) if side < len(arcs) else sinks[side - len(arcs)]
        expanded.append((source, ('taxon', i)))

    indegrees = Counter(target for _, target in expanded)
    reticulations = {v for v, indegree in indegrees.items() if indegree == 2}
    candidates = [
        [i for i, (_, target) in enumerate(expanded) if target == v]
        for v in reticulations
    ]
    resolved = set()
    for selected in product(*candidates):
        children = defaultdict(list)
        for i, (source, target) in enumerate(expanded):
            if target not in reticulations or i in selected:
                children[source].append(target)
        order = [0]
        for vertex in order:
            order.extend(children[vertex])
        clades = {}
        for vertex in reversed(order):
            if isinstance(vertex, tuple) and vertex[0] == 'taxon':
                clades[vertex] = frozenset({vertex[1]})
            else:
                clades[vertex] = frozenset().union(*(clades[child] for child in children[vertex]))
        paired = {clade for clade in clades.values() if len(clade) == 2}
        assert len(paired) == 1
        resolved.update(paired)
    return len(resolved) - 1


def verify_coefficients():
    checked = 0
    for level in (1, 2, 3):
        for arcs in generators(level):
            sinks, distinct_rows, repeated_rows = coefficients(arcs)
            distinct = {row[:3]: row[3] for row in distinct_rows}
            repeated = {row[:2]: row[2] for row in repeated_rows}
            sides = range(len(arcs) + len(sinks))
            for positions in combinations(sides, 3):
                assert literal_bonus(arcs, sinks, positions) == distinct.get(positions, 0)
                checked += 1
            for side in range(len(arcs)):
                for other in sides:
                    if other != side:
                        assert literal_bonus(arcs, sinks, (side, side, other)) == repeated.get((side, other), 0)
                        checked += 1
    print(f'{checked} generator coefficients independently verified through level 3.')


if __name__ == '__main__':
    verify_coefficients()
