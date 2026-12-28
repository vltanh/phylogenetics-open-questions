"""Validate the scheduled paths as compatible BHV splits and legal Towering jumps."""

from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
import random

from solve import Module, parse, solve, split_state


def compatible(splits, leaves):
    for A, B in combinations(splits, 2):
        assert A <= leaves and B <= leaves
        assert not (A & B) or A <= B or B <= A


def prune_squared(vector, leaves, omit):
    """Project a state through a legal jump, accumulating squared lengths."""
    target = leaves - omit
    result = {}
    for support, length in vector.items():
        part = support - omit
        assert part
        if len(support) > 1:
            assert min(len(part), len(target - part)) >= 2
        result[part] = result.get(part, 0) + length**2
    return result


def check_path(anchors, modules, modes):
    events = {Q(0), Q(1), *(m.event(d) for m, d in zip(modules, modes, strict=True))}
    total = sum(m.drop_squared if d else m.keep_squared
                for m, d in zip(modules, modes, strict=True))
    leaves = frozenset(split_state(anchors, modules, Q(0), modes=modes))
    taxa = {next(iter(a)) for a in leaves if len(a) == 1}
    assert len(taxa) == 6 * len(modules) + 1
    times = sorted(events)
    for earlier, later in zip(times, times[1:]):
        start = split_state(anchors, modules, earlier, modes=modes)
        end = split_state(anchors, modules, later, before=True, modes=modes)
        middle = split_state(anchors, modules, (earlier + later) / 2, modes=modes)
        compatible(set(start) | set(end), taxa)
        assert all(2 * middle.get(s, 0) == start.get(s, 0) + end.get(s, 0)
                   for s in set(start) | set(end) | set(middle))
        squared = sum((start.get(s, 0) - end.get(s, 0))**2 for s in set(start) | set(end))
        assert squared == total * (later - earlier)**2
    for event in times[1:-1]:
        before = split_state(anchors, modules, event, before=True, modes=modes)
        after = split_state(anchors, modules, event, modes=modes)
        omit = {f"{i}:x" for i, (m, d) in enumerate(zip(modules, modes, strict=True))
                if d and m.event(True) == event}
        assert all(frozenset({x}) not in before and frozenset({x}) not in after for x in omit)
        assert prune_squared(before, taxa, omit) == prune_squared(after, taxa, omit)


def verify():
    rng = random.Random(20261204)
    schedules = 0
    for _ in range(60):
        modules = [Module(*(Q(rng.randrange(1, 13), 2) for _ in range(4)), Q(100),
                          *(Q(rng.randrange(1, 13), 2) for _ in range(2)))
                   for _ in range(rng.randrange(2, 7))]
        anchors = Q(100)
        squared, _ = solve(anchors, modules)
        assert squared == min(
            sum(m.drop_squared if d else m.keep_squared
                for m, d in zip(modules, modes, strict=True))
            for modes in product((False, True), repeat=len(modules))
        )
        for modes in product((False, True), repeat=len(modules)):
            check_path(anchors, modules, modes)
            schedules += 1

    sample = json.loads(Path(__file__).with_name("example.json").read_text())
    anchors, modules = parse(sample)
    d2, events = solve(anchors, modules)
    assert d2 == 32 and events == [(Q(1, 4), 0, True), (Q(3, 4), 1, True)]
    assert d2 < 40  # Joint prune-and-regraft cost is twice sqrt(10).
    try:
        solve(Q(2), modules)
    except ValueError:
        pass
    else:
        raise AssertionError("The insufficient separator certificate was accepted")
    print(f"60 weighted inputs, {schedules} compatible schedules")
    print("Exact squared distance 32 versus 40 for a joint prune-and-regraft")


if __name__ == "__main__":
    verify()
