"""Small exact checks for shifted rows, path enumeration and full displays."""
from fractions import Fraction as F
from itertools import product

from decide import (adds, decide, display, factors, partitions, paths, profiles,
                    realize, screen, validate)


def test():
    assert [len(list(partitions(i))) for i in range(6)] == [1, 1, 2, 5, 15, 52]
    for bits in product([0, 1], repeat=6):
        row = {i for i, b in enumerate(bits) if b}
        if not row:
            continue
        for d in (1, 2, 3):
            found = any({a+x for x in base for a in [0, d]} == row
                        for b in product([0, 1], repeat=6)
                        for base in [{i for i, flag in enumerate(b) if flag}])
            assert adds(row, (0, d)) == found
    assert set(factors([{0, 2, 3, 5}, {3, 5}])) == {(0, 2)}
    assert not list(factors([{0, 1, 2}, {0, 1, 3}]))
    target = {"r": {"b": {1}}, "b": {"x": {2}, "w": {1}},
              "w": {"x": {2}, "y": {1}}}
    assert {frozenset(s) for s in profiles(target, "b")} == {
        frozenset(r) for r in [{2, 3}, {2}, {0}, {1}]}
    assert set(display(paths(target))) == {
        (((3, "x"), (3, "y")), (1,)), (((4, "x"), (3, "y")), (2,))}
    assert not screen(target)
    assert decide(target) is None
    for a, b in product([F(1, 2), 1], [1, 2]):
        net = {"r": {"x": {a, a+1}, "y": {b}, "z": {1, 2}}}
        assert not screen(net)
        assert decide(net) is None
    tree = {"r": {"v": {1, 3}}, "v": {"x": {1}, "y": {2}}}
    assert decide(tree) is None
    test_rows = [((1,), (4, "x")), ((2,), (4, "x")),
                 ((1,), (2, "y")), ((2,), (3, "y"))]
    mixed = realize(test_rows, (0, 0, 0, 0))
    validate(mixed)
    assert sum(p[-1] == (4, "x") for p in paths(mixed)) == 2
    assert len(set(display(paths(mixed)))) == 4
    try:
        decide(mixed)
    except ValueError as error:
        assert "violates NELP" in str(error)
    else:
        raise AssertionError("non-NELP input accepted")
    print("Row tests, full display comparisons and closed divergence checks passed.")


if __name__ == "__main__":
    test()
