#!/usr/bin/env python3
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from scenario import edits, scenario


def check_witness(observed, result, segment_loss):
    score, tree, paths = result
    seen = {}
    def visit(tree):
        if len(tree) == 2:
            label, word = tree
            assert word == observed[label]
            mask = 1 << label
        else:
            word, left, right = tree
            left, right = visit(left), visit(right)
            assert not left & right
            mask = left | right
        seen[mask] = word
        return mask
    assert visit(tree) == (1 << len(observed)) - 1
    assert score == sum(len(script) for _, _, _, script in paths)
    families = {abs(item) for word in observed for item in word}
    for parent, child, start, script in paths:
        assert start == seen[parent]
        current = start
        for move, next_word in script:
            assert (next_word, move) in set(edits(current, families, 8, segment_loss))
            current = next_word
        assert current == seen[child]


def direct_two_move_check(observed):
    # Independent exhaustive three-leaf topology enumeration. Distances are
    # computed by repeated set union through at most two permitted edges.
    families = {abs(item) for word in observed for item in word}
    signs = sorted(families) + sorted(-x for x in families)
    cap = max(map(len, observed)) + 2
    states = [p for n in range(cap + 1) for p in product(signs, repeat=n)]
    def distances(state):
        d = {state: 0}
        current = {state}
        for depth in (1, 2):
            current = {new for old in current for new, _ in edits(old, families, cap, False)} - d.keys()
            d.update((new, depth) for new in current)
        return d
    table = {s: distances(s) for s in states}
    best = 3
    for s in states:
        for t, edge in table[s].items():
            for a in range(3):
                first, second = [j for j in range(3) if j != a]
                terminal = table[s].get(observed[a], 3)
                b = table[t].get(observed[first], 3)
                c = table[t].get(observed[second], 3)
                best = min(best, edge + terminal + b + c)
    return None if best == 3 else best


def main():
    for a, b, expected_move in [
        ((1,), (1, 2), "insert"), ((1, 2), (1,), "delete"),
        ((1, 2), (1, 1, 2), "duplicate"),
        ((1, 2), (-2, -1), "reverse"), ((1, 2), (2, 1), "transpose"),
    ]:
        choices = set(edits(a, {1, 2}, 4, False))
        assert (b, expected_move) in choices
    cases = [
        ((1,), (1, 1), (-1,)),
        ((1,), (2,), (1, 2)),
        ((1, 2), (2, 1), (-2, -1)),
        ((1, 1), (1, 2), (2, 2)),
        ((1,), (1,), (1,)),
        ((), (), (1, 1)),
    ]
    for observed in cases:
        expected = direct_two_move_check(observed)
        result = scenario(observed, 2)
        assert (result[0] if result is not None else None) == expected
        if result:
            check_witness(observed, result, False)
    observed = ((1,), (1,), (-1,), (-1,))
    result = scenario(observed, 1)
    assert result[0] == 1
    check_witness(observed, result, False)
    assert scenario(observed, 0) is None
    observed = ((1, 1), ())
    result = scenario(observed, 1, segment_loss=True)
    assert result[0] == 1
    check_witness(observed, result, True)
    assert scenario(observed, 1, segment_loss=False) is None
    print("Five edit operations, six explicit three-leaf searches, and two scoped witnesses passed")


if __name__ == "__main__":
    main()
