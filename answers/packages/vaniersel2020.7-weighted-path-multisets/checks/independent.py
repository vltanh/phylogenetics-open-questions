"""Check the real fibre through a graph-incidence adjugate over the rationals."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
import json
import sys
from pathlib import Path
from subprocess import check_output
from tempfile import NamedTemporaryFile

PACKAGE = Path(__file__).resolve().parents[1]
PAIRS = [(0, 1), (0, 2), (1, 2)]
EDGES = [(3, 5), (5, 6), (4, 6), (3, 7), (4, 7), (3, 4), (0, 5), (1, 6), (2, 7)]
AMBIGUOUS = [(12, 14, 26), (12, 18, 20, 30), (8, 20, 22, 30)]
CENTER_A = (4, 10, 2, 13, 3, 2, 2, 2, 1)
CENTER_B = (6, 10, 4, 12, 2, 2, 1, 1, 1)
CENTER_C = (16, 14, 18, 22, 2, 10, 3, 4, 1)


def path_masks(edges, start, finish):
    queue = [(start, (start,), frozenset())]
    masks = []
    while queue:
        vertex, seen, used = queue.pop(0)
        if vertex == finish:
            masks.append(tuple(int(i in used) for i in range(len(edges))))
            continue
        for i, (x, y) in enumerate(edges):
            if vertex in (x, y):
                nxt = x + y - vertex
                if nxt not in seen:
                    queue.append((nxt, (*seen, nxt), used | {i}))
    return masks


def det(matrix):
    """Bareiss fraction-free determinant."""
    a = [list(row) for row in matrix]
    sign, previous = 1, 1
    for j in range(len(a) - 1):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        if j != pivot:
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        now = a[j][j]
        for i in range(j + 1, len(a)):
            for k in range(j + 1, len(a)):
                q, rem = divmod(a[i][k] * now - a[i][j] * a[j][k], previous)
                assert rem == 0
                a[i][k] = q
        previous = now
    return sign * a[-1][-1]


def invert(matrix):
    dimension = len(matrix)
    determinant = det(matrix)
    if not determinant:
        return None
    return [
        [Fraction((-1)**(i+j) * det([row[:i] + row[i+1:]
                                    for k, row in enumerate(matrix) if k != j]), determinant)
         for j in range(dimension)]
        for i in range(dimension)
    ]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def fibre(data, operators):
    all_rows = sum(operators, [])
    edge_count = len(all_rows[0])
    for indices in combinations(range(len(all_rows)), edge_count):
        inverse = invert([all_rows[i] for i in indices])
        if inverse is not None:
            break
    else:
        raise AssertionError("the path-incidence matrix is singular")
    accepted = set()
    for chosen in product(*(permutations(row) for row in data)):
        assignment = sum(chosen, ())
        square_target = [assignment[i] for i in indices]
        point = tuple(dot(row, square_target) for row in inverse)
        if min(point) >= 0 and all(dot(row, point) == z for row, z in zip(all_rows, assignment, strict=True)):
            accepted.add(point)
    return accepted


def canon(edges):
    return min(
        tuple(sorted(tuple(sorted((ren.get(a,a), ren.get(b,b)))) for a,b in edges))
        for index in permutations(range(3,8))
        for ren in [dict(zip(range(3,8), index))]
    )


def check_eight_vertex_topology():
    matches = set()
    for core in combinations(combinations(range(3,8), 2), 6):
        degrees = Counter(v for edge in core for v in edge)
        if any(degrees[v] == 0 or degrees[v] > 3 for v in range(3,8)):
            continue
        pending = [v for v in range(3,8) for _ in range(3-degrees[v])]
        for attachments in set(permutations(pending)):
            edges = [*core,*enumerate(attachments)]
            if [len(path_masks(edges, *pair)) for pair in PAIRS] == [3,4,4]:
                matches.add(canon(edges))
    assert matches == {canon(EDGES)}


def check_decimal_cli():
    with NamedTemporaryFile("w", suffix=".json") as temp:
        temp.write('{"n":3,"rows":[[0,1,[0.1]],[0,2,[0.2]],[1,2,[0.3]]]}')
        temp.flush()
        output = json.loads(check_output([sys.executable,
                                           str(PACKAGE / "algorithm/solve.py"), temp.name]))
    # Pair distances give a boundary star with an edge of zero length.
    assert output["status"] == "infeasible"


def check():
    check_eight_vertex_topology()
    paths = [path_masks(EDGES, *pair) for pair in PAIRS]
    assert fibre(AMBIGUOUS, paths) == {CENTER_A, CENTER_B}
    assert all(sum(v) == 39 and min(v) > 0 for v in (CENTER_A, CENTER_B))
    for step in (Fraction(-1, 1000), Fraction(1, 1000)):
        for center, cardinality in ((CENTER_A, 2), (CENTER_C, 1)):
            moved = tuple(x + (i - 4) * step for i, x in enumerate(center))
            data = [tuple(dot(row, moved) for row in group) for group in paths]
            result = fibre(data, paths)
            assert moved in result and len(result) == cardinality
            assert len({sum(w) for w in result}) == 1 and all(min(w) > 0 for w in result)
    check_decimal_cli()
    print("Independent topology enumeration, incidence adjugate, and exact decimal input checks passed.")


if __name__ == "__main__":
    check()
