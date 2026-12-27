"""Compare the exact merger and its failure threshold with direct enumeration."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from merger import Candidate, first_failure, merge


def positions(active):
    for k in range(len(active) + 1):
        yield from map(frozenset, combinations(active, k))


def cost(truth, values, weights):
    return sum(w for real, seen, w in zip(truth.records, values, weights)
               if seen is not None and real != seen)


def brute(catalogue, observed, weights, joint):
    active = {i for i, value in enumerate(observed) if value is not None}
    feasible = []
    for chosen in positions(active):
        for truth in catalogue:
            if any(truth.records[i] != observed[i] for i in chosen):
                continue
            if any(not chosen.intersection(proof) for _, proof in truth.events):
                continue
            if joint is not None and not joint(truth, chosen):
                continue
            feasible.append(((sum(weights[i] for i in chosen), truth.score), truth.key))
    best = max((objective for objective, _ in feasible), default=None)
    return {key for objective, key in feasible if objective == best}


def compare(catalogue, alphabets, weights, erased, joint, stats):
    forced = {i for i, options in enumerate(alphabets) if len(options) == 1}
    attack = first_failure(catalogue, weights, erased, forced, joint)
    smallest = None
    choices = [(None,) if i in erased else options for i, options in enumerate(alphabets)]
    for received in product(*choices):
        result = merge(catalogue, received, weights, joint)
        winners = {r.candidate.key for r in result}
        assert winners == brute(catalogue, received, weights, joint)
        stats["objective_checks"] += 1
        for revision in result:
            assert revision.repaired == revision.candidate.records
            assert revision.erased == erased
            assert revision.changed == {
                i for i, seen in enumerate(received) if i not in erased and seen != revision.repaired[i]}
            assert revision.cost == cost(revision.candidate, received, weights)
            assert revision.retained == set(range(len(received))) - erased - revision.changed
        for truth in catalogue:
            if winners != {truth.key}:
                amount = cost(truth, received, weights)
                smallest = amount if smallest is None else min(amount, smallest)
    assert (None if attack is None else attack.cost) == smallest
    stats["sharp_threshold_checks"] += 1
    if attack is None:
        return
    received = attack.profile(lambda i, v: next(x for x in alphabets[i] if x != v))
    result = merge(catalogue, received, weights, joint)
    winning = {r.candidate.key for r in result}
    if attack.other is None:
        assert cost(attack.first, received, weights) == attack.cost
        assert attack.first.key not in winning
        stats["provenance_attacks"] += 1
    else:
        assert max(cost(c, received, weights) for c in (attack.first, attack.other)) == attack.cost
        assert any(winning != {c.key} for c in (attack.first, attack.other))
        stats["collision_attacks"] += 1


def joint_assignment(candidate, retained):
    """Separate event occurrences can only be attributed once."""
    options = [retained.intersection(s) for _, s in candidate.events]
    return any(len(set(w)) == len(w) for w in product(*options))


def verify(stats):
    rng = Random(490652)
    for k in range(42):
        alphabets = tuple((0,) if rng.randrange(7) == 0 else (0, 1, 2) if i == 0 else (0, 1)
                          for i in range(4))
        weights = [Fraction(rng.randrange(9), rng.randint(1, 4)) for _ in alphabets]
        catalogue = []
        for name in range(1 + k % 5):
            record = tuple(rng.choice(options) for options in alphabets)
            events = tuple((event, frozenset(i for i in range(len(record)) if rng.randrange(2)))
                           for event in range(rng.randrange(3)))
            catalogue.append(Candidate(name, record, events, rng.randint(-1, 1)))
        for erased in positions(range(len(alphabets))):
            compare(catalogue, alphabets, weights, erased,
                    joint_assignment if k % 2 else None, stats)

    # Both events can use position 0, but a joint assignment must retain a second witness.
    truth = Candidate("A", (0, 0, 0), (("x", {0, 1}), ("y", {0, 2})))
    assert first_failure([truth], [4, 1, 1]).cost == 5
    assert first_failure([truth], [4, 1, 1], joint=joint_assignment).cost == 2
    assert first_failure([truth], [4, 1, 1], forced={0}) is None
    compare([truth], ((0, 1),) * 3, (4, 1, 1), frozenset(), joint_assignment, stats)
    assert not merge([truth], (0, 1, 1), joint=joint_assignment)

    # Equal weight permits different retained sets. Global score refinement selects B.
    a, b = Candidate("A", (0, 0), score=2), Candidate("B", (1, 1), score=3)
    selected, = merge((a, b), (0, 1))
    assert selected.candidate == b and selected.retained == {1}
    assert {r.candidate for r in merge((a, Candidate("B", (1, 1), score=2)), (0, 1))} == {
        a, Candidate("B", (1, 1), score=2)}
    for invalid in (
        lambda: merge([Candidate("N", (0,), (("r", {0}), ("r", {0})))], (0,)),
        lambda: merge([Candidate("N", (0,), (("r", {1}),))], (0,)),
        lambda: merge([a, a], (0, 0)),
        lambda: merge([a], (0, 0), [1, -1]),
        lambda: merge([a], (0,)),
        lambda: merge([Candidate("N", (None,))], (0,)),
        lambda: first_failure([a, b], forced={0}),
    ):
        try:
            invalid()
        except ValueError:
            stats["rejected_inputs"] += 1
        else:
            raise AssertionError("invalid catalogue or observations")


if __name__ == "__main__":
    results = Counter()
    verify(results)
    print(json.dumps(dict(results), sort_keys=True, indent=2))
