"""Small exact checks for shifted rows, path enumeration and full displays."""
from fractions import Fraction as F
from itertools import product

from decide import (adds, decide, display, factors, partitions, paths, profiles,
                    realize, screen, validate)


def test_attaining():
    """Compare the length equations to factoring the full measured rows."""
    for a, d, b, c, x, y, z, w in product((1, 2, 3), repeat=8):
        g = {"r": {"o": {1}}, "o": {"t": {a}, "v": {d}},
             "v": {"t": {c}, "u": {b}}, "t": {"X": {x}, "Y": {y}},
             "u": {"X": {z}, "Y": {w}}}
        expected = b == a and c == d+a and z == x and w == y
        assert set(factors(profiles(g, "o"))) == ({(0, d)} if expected else set())
        ps = list(paths(g))
        if len(ps) != len({p[-1] for p in ps}):
            assert not expected
            continue
        for extra in (False, True):
            if extra:
                g["r"].update({"Z": {2}, "W": {4}})
            assert screen(g) == expected
            n = decide(g)
            assert (n is not None) == expected
            if n is not None:
                assert set(display(paths(n))) == set(display(paths(g)))
                assert n["r"]["o"] == {1, 1+d}


def test_small_cones():
    choices = ({1}, {2}, {1, 2})
    optional = (*choices, set())
    for a, b, j, x, y, u, v in product(choices, choices, optional, choices,
                                       optional, choices, choices):
        if not j and not y:
            continue
        g = {"r": {"a": {1}}, "a": {"t": a, "u": b},
             "t": {"X": x}, "u": {"X": u, "Y": v}}
        if j:
            g["t"]["u"] = j
        if y:
            g["t"]["Y"] = y
        ps = list(paths(g))
        if len(ps) == len({p[-1] for p in ps}):
            assert not list(factors(profiles(g, "a", singletons=False)))
            assert decide(g) is None


def test():
    test_attaining()
    test_small_cones()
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
