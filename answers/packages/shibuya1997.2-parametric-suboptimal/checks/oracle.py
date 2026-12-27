"""Exact boundary checks for domain certification and path distinctness."""

from fractions import Fraction as F

from solver import Edge, Graph, NearOptimal, box, optimum_diagram, vertices


if __name__ == "__main__":
    zero = Edge(1, (0, 0), ("zero",))
    varying = Edge(1, (0, 1), ("varying",))
    graph = Graph(((zero, zero, varying), ()))
    try:
        optimum_diagram(graph, ((0, -1),))
    except ValueError as exception:
        assert "bounded" in str(exception)
    else:
        raise AssertionError("A half-line has a vertex and is unbounded")

    diagram = optimum_diagram(graph, box([(-1, 1)]))
    query = NearOptimal(graph, diagram, (0, 0))
    result = dict(query.paths())
    assert set(result) == {(zero,), (varying,)}
    assert len(tuple(query.paths())) == len(result)
    assert vertices(query.region(result[(zero,)]), 1) == ((F(0),), (F(1),))
    assert vertices(query.region(result[(varying,)]), 1) == ((F(-1),), (F(0),))
    assert query.possible_labels() == {zero.label, varying.label}
    assert all(query.can_avoid(label) for label in query.possible_labels())

    singleton = Graph(((),), dimension=2)
    point = ((0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
    point_diagram = optimum_diagram(singleton, point)
    assert point_diagram.support == ((F(0), F(0)),)
    assert tuple(NearOptimal(singleton, point_diagram, (0, 0, 0)).paths()) == (((), (0, 0, 0)),)
    print("Compactness, parallel path identity and degenerate parameters passed exact checks.")
