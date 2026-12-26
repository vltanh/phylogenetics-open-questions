"""Verify transition grades by recursive composition over the witness trees."""

from functools import cache
from itertools import combinations_with_replacement


def tree(shape, arity):
    """Complete an internal skeleton to a full tree of the specified arity."""
    return tuple(tree(child, arity) for child in shape) + (None,) * (arity - len(shape))


@cache
def grades(subtree, state, face_only):
    if subtree is None:
        return frozenset({(0, 0, 0, 0)})
    result = {(0, 0, 0, 0)}
    for child in subtree:
        child_grades = set()
        for child_state in range(2):
            if face_only and state == 0 and child_state == 1:
                continue
            edge_type = 2 * state + child_state
            for grade in grades(child, child_state, face_only):
                child_grades.add(tuple(c + (i == edge_type) for i, c in enumerate(grade)))
        result = {tuple(a + b for a, b in zip(left, right))
                  for left in result for right in child_grades}
    return frozenset(result)


def totals(columns):
    return tuple(map(sum, zip(*columns)))


def check(shape, arity):
    witness = tree(shape, arity)
    face = grades(witness, 0, True) | grades(witness, 1, True)
    full = grades(witness, 0, False) | grades(witness, 1, False)
    assert face == {grade for grade in full if grade[1] == 0}
    internal = 9 if arity == 2 else 5

    def full_grade(k, j):
        return (arity * (internal - k), 0, arity * k - j, j)

    if arity == 2:
        repeated = full_grade(2, 3)
        expected = {(full_grade(0, 0), full_grade(0, 0), full_grade(6, 9))}
    else:
        repeated = full_grade(3, 3 * arity - 1)
        expected = {(full_grade(0, 0), full_grade(4, 4 * arity - 3 + t),
                     full_grade(5, 5 * arity - t)) for t in range(3)}

    cubic = tuple(3 * n for n in repeated)
    assert {tuple(sorted(m)) for m in expected} | {(repeated,) * 3} == {
        m for m in combinations_with_replacement(sorted(face), 3) if totals(m) == cubic
    }
    assert all(repeated not in m for m in expected)
    quadratic = tuple(2 * n for n in repeated)
    assert {m for m in combinations_with_replacement(sorted(full), 2) if totals(m) == quadratic} == {
        (repeated, repeated)
    }


if __name__ == "__main__":
    e = ()
    s1 = (e, e)
    binary = (e, (s1, s1))
    regular = (e, e, (e,))
    check(binary, 2)
    for d in range(3, 7):
        check(regular, d)
    print("Recursive transition grades verify the cubic fibers and isolate the quadratic grade.")
