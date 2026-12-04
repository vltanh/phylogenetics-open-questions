"""Exact synthetic checks of the mixed-degree reduction and the prior gadget."""

from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from reduction import anchor, caterpillar, clades, compatible, cover_witness, reduction, restrict


def binary(tree):
    return isinstance(tree, str) or (len(tree) == 2 and all(map(binary, tree)))


def check_cover_and_conflicts():
    universe = range(1, 7)
    sets = [(1, 2, 3), (4, 5, 6), (1, 3, 5)]
    instance = reduction(universe, sets)
    assert binary(instance.binary)
    assert all(map(binary, instance.second))
    assert clades(instance.binary)[0] == clades(instance.second)[0] == instance.labels
    witness = cover_witness(instance, {0, 1})
    assert len(witness) == instance.threshold
    assert compatible(instance.binary, instance.second, witness)
    left, right, anchors = anchor(instance)
    assert compatible(left, right, witness | anchors, unrooted=True)
    assert len(witness | anchors) == instance.threshold + len(instance.labels) + 1
    for private, occurrence in zip(instance.baseline, instance.payload):
        for a, b in combinations(private, 2):
            for block in occurrence.values():
                for c in block:
                    conflict = frozenset([a, b, c])
                    assert not compatible(instance.binary, instance.second, conflict)
                    assert not compatible(left, right, conflict | {min(anchors)}, unrooted=True)
    for i, j in combinations(range(len(sets)), 2):
        for u in set(sets[i]) & set(sets[j]):
            for a in combinations(instance.payload[i][u], 2):
                for b in combinations(instance.payload[j][u], 2):
                    conflict = frozenset(a + b)
                    assert not compatible(instance.binary, instance.second, conflict)
                    assert not compatible(left, right, conflict | {min(anchors)}, unrooted=True)
    print("PASS: yes-instance threshold, binary inputs, exact local conflicts with and without root")


def check_threshold_arithmetic():
    sets = [{1, 2, 3}, {1, 4, 5}, {1, 2, 6}]
    assert set.union(*sets) == set(range(1, 7))
    assert all(a & b for a, b in combinations(sets, 2))
    instance = reduction(range(1, 7), sets)
    one_full = cover_witness(instance, {0}) | {instance.baseline[0][0]}
    assert compatible(instance.binary, instance.second, one_full)
    assert len(one_full) == instance.threshold - 1
    for q in range(1, 100):
        p = q + 2
        b = 2 * p + 2
        assert 3 * p - b == p - 2
        assert (q - 1) * (p - 1) == q * (p - 2) - 1
        for v in range(2 * p + 2):
            assert v + 1 <= b
    print("PASS: tight no-instance witness and 99 threshold arithmetic checks")


def check_printed_construction():
    sets = [{1, 2, 3}, {1, 4, 5}, {1, 2, 6}]
    assert all(a & b for a, b in combinations(sets, 2))
    baseline = [tuple(f"s{i},{j}" for j in range(1, 6)) for i in range(1, 4)]
    payload = [[(f"a{i},{e}", f"a'{i},{e}") for e in sorted(s)]
               for i, s in enumerate(sets, 1)]
    first = caterpillar([caterpillar(bs[:4] + (bs[4:] + tuple(block),))
                         for bs, block in zip(baseline, payload)])
    elements = []
    for e in range(1, 7):
        occurrences = [(a, b) for s, block in zip(sets, payload)
                       for u, (a, b) in zip(sorted(s), block) if e == u]
        unprimed, primed = zip(*occurrences)
        elements.append(caterpillar(unprimed + primed))
    second = tuple(elements) + tuple(map(caterpillar, baseline))
    keep = frozenset(baseline[0][:1] + baseline[1] + baseline[2] +
                     tuple(a for pair in payload[0] for a in pair))
    assert len(keep) == 5 * len(sets) + 2
    assert set(clades(restrict(second, keep))[1]) <= set(clades(restrict(first, keep))[1])
    print("PASS: 17-leaf false positive to the threshold in printed Figures 8–9")


if __name__ == "__main__":
    check_cover_and_conflicts()
    check_threshold_arithmetic()
    check_printed_construction()
