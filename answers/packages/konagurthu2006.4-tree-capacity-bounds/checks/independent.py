"""Fixed objective, directed ancestral hull and overlap regressions on synthetic symbols."""

from fractions import Fraction as Q
from itertools import combinations, product

from tree_capacity import GAP, Objective, Piece, ProjectedTable, incremental, make_lower, unit_cost
from verify import enumerate_paths, literal_scorer


def fixed_cost_snapshot():
    source = unit_cost('AB', gap=2)
    source['A', 'B'] = 7
    source['B', 'A'] = 3
    mutable_row = ['A']
    pair_terms = {(0,1): source}
    data = Objective((mutable_row, 'B'), 'AB', pair_terms=pair_terms)
    assert data.piece((0,1)).column_cost(('A','B')) == 7
    assert data.piece((1,0)).column_cost(('B','A')) == 7
    source['B', 'A'] = 11
    source['A', 'B'] = 13
    pair_terms.clear()
    mutable_row[0] = 'B'
    assert data.score(((0,1),)) == 7
    assert data.piece((0,1)).column_cost(('B','A')) == 3
    assert data.piece((1,0)).column_cost(('A','B')) == 3
    edge = unit_cost('AB')
    tree = Objective(('A', 'B'), 'AB', edges=((2,0,edge),(2,1,edge)))
    edge['A', 'B'] = edge['B', 'A'] = 9
    assert tree.score(((0,1),)) == 1


def distinct_restricted_tables():
    piece = Piece((0,1), frozenset({('pair',(0,1))}), None)
    first = ProjectedTable(piece, {}, {(0,0): Q(1), (1,0): Q(4)}, (), Q(1))
    second = ProjectedTable(piece, {}, {(0,0): Q(2), (1,0): Q(7)}, (), Q(2))
    lower = make_lower((0,2), [((first, Q(1)),), ((second, Q(1)),)])
    assert lower((1,0)) == 7 and lower((0,1)) == 2
    disjoint = make_lower((2,3), [((second, Q(1)),)])
    assert disjoint((1,0)) == disjoint((0,0)) == 2


def deep_oriented_hull():
    states = ('A','B',GAP)
    edges = []
    topology = ((7,6),(7,2),(7,3),(6,5),(5,4),(4,0),(4,1))
    for index, (parent,child) in enumerate(topology):
        matrix = {(a,b): Q(0) if a == b == GAP else Q((3*i + j + index) % 7, 3)
                  for (i,a),(j,b) in product(enumerate(states), repeat=2)}
        edges.append((parent,child,matrix))
    weights = {(0,2): unit_cost('AB',gap=4),(1,3): unit_cost('AB',gap=3)}
    data = Objective(('AB','A','B',''), 'AB', edges=edges, pair_terms=weights)
    for size in range(2,len(data.leaves)+1):
        for group in combinations(data.leaves,size):
            _, literal = literal_scorer(data,group)
            for pattern in product(states,repeat=size):
                assert data.piece(group).column_cost(pattern) == literal(pattern)
    goal = tuple(map(len,data.rows))
    literal, _ = literal_scorer(data,data.leaves)
    expected = min(literal(path) for path in enumerate_paths(goal))
    for limit in (1,2,3):
        answer, tables, budget = incremental(data, max_projection=limit)
        assert literal(answer.path) == answer.optimum == expected
        for path in enumerate_paths(goal):
            if literal(path) > budget:
                continue
            counts = [0] * len(goal)
            for column in ((), *path):
                for row in column:
                    counts[row] += 1
                for group, table in tables.items():
                    assert tuple(counts[i] for i in group) in table.through


if __name__ == '__main__':
    fixed_cost_snapshot()
    distinct_restricted_tables()
    deep_oriented_hull()
    print('PASS: immutable costs, order-independent pieces, distinct restrictions, and exact oriented-tree scores')
