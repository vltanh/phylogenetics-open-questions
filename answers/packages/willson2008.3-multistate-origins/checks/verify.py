"""Exhaustive synthetic checks of the event encoding and source recurrence."""

from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from reconstruct import hierarchy, reconstruct_events, reconstruct_genomes


NETWORKS = (
    # A tree.
    (((), (0,), (0,), (1,), (1,)), (0, 2, 3, 4)),
    # A terminal hybrid and one ordinary child per hybrid parent.
    (((), (0,), (0,), (1,), (2,), (1, 2)), (0, 3, 4, 5)),
    # A hybrid with two normal children.
    (((), (0,), (0,), (1,), (2,), (1, 2), (5,), (5,)), (0, 3, 4, 6, 7)),
    # An unobserved hybrid with one ordinary child and another hybrid child.
    (
        ((), (0,), (0,), (0,), (1,), (2,), (3,), (1, 2), (7,), (3, 7)),
        (0, 4, 5, 6, 8, 9),
    ),
)


def direct_binary_history(parents, state):
    origins = [
        bool(state[v] and all(not state[p] for p in group))
        for v, group in enumerate(parents)
    ]
    if state[0] or sum(origins) > 1:
        return False
    for v, group in enumerate(parents):
        if len(group) == 1 and state[group[0]] and not state[v]:
            return False
        if len(group) > 1 and not state[v] and any(origins[p] for p in group):
            return False
    return True


def check_binary():
    matched = 0
    rejected = 0
    for parents, base in NETWORKS:
        possibilities = {}
        for bits in product((False, True), repeat=len(parents) - 1):
            pattern = (False,) + bits
            if direct_binary_history(parents, pattern):
                observed = tuple(pattern[v] for v in base)
                assert observed not in possibilities
                possibilities[observed] = pattern
        for sample in product((False, True), repeat=len(base)):
            given = {v: {0} if bit else set() for v, bit in zip(base, sample, strict=True)}
            if sample in possibilities:
                carrier, origins = reconstruct_events(parents, given)
                assert tuple(bool(x) for x in carrier) == possibilities[sample]
                assert sum(len(x) for x in origins) <= 1
                matched += 1
            else:
                try:
                    reconstruct_events(parents, given)
                except ValueError:
                    rejected += 1
                else:
                    raise AssertionError("incompatible observations were accepted")
    print(f"{matched} feasible and {rejected} infeasible binary patterns matched")


def check_multistate():
    rng = Random(348)
    alphabet = {
        bits: frozenset(i for i, present in enumerate(bits) if present)
        for bits in product((False, True), repeat=3)
    }
    checks = 0
    for parents, base in NETWORKS:
        legal = [
            (False,) + bits for bits in product((False, True), repeat=len(parents) - 1)
            if direct_binary_history(parents, (False,) + bits)
        ]
        for _ in range(150):
            whole = tuple(zip(*rng.choices(legal, k=3), strict=True))
            observed = {v: (whole[v],) for v in base}
            states, _ = reconstruct_genomes(parents, observed, [alphabet])
            assert states == tuple((value,) for value in whole)
            checks += 1
    states = hierarchy({"A": None, "B": "A", "C": "B", "D": "B"})
    parents = ((), (0,), (0,), (1,), (1,))
    obs = {0: ("A",), 2: ("A",), 3: ("C",), 4: ("D",)}
    found, origins = reconstruct_genomes(parents, obs, [states])
    assert found == (("A",), ("B",), ("A",), ("C",), ("D",))
    assert origins[1] == {(0, "B")} and origins[3] == {(0, "C")}
    # Both parent-origin states cannot fit one allowed allele at the hybrid.
    parents = ((), (0,), (0,), (1,), (2,), (1, 2))
    manual = {"A": set(), "B": {"b"}, "C": {"c"}}
    contradiction = {0: ("A",), 1: ("B",), 2: ("C",), 3: ("B",), 4: ("C",), 5: ("B",)}
    try:
        reconstruct_genomes(parents, contradiction, [manual])
    except ValueError:
        pass
    else:
        raise AssertionError("a non-admissible history was accepted")
    # Every binary projection can be valid while the decoded state is absent.
    parents = NETWORKS[0][0]
    no_pure_event = {"A": set(), "C": {"e", "c"}, "D": {"e", "d"}}
    observations = {0: ("A",), 2: ("A",), 3: ("C",), 4: ("D",)}
    try:
        reconstruct_genomes(parents, observations, [no_pure_event])
    except ValueError as error:
        assert str(error) == "reconstructed events do not encode a state"
    else:
        raise AssertionError("a missing alphabet state was accepted")
    print(f"{checks + 1} multistate histories reconstructed exactly")


def check_reticulate_hierarchy():
    parents = ((), (0,), (0,), (1,), (2,), (3,), (4,), (3, 4), (7,), (7,))
    base = (0, 1, 2, 5, 6, 8, 9)
    binary = {0: set(), 1: {1}}
    tree = hierarchy({"A": None, "B": "A", "C": "B", "D": "C"})
    alphabets = [tree] + [binary] * 7
    steady = ["A", "B", "A", "C", "A", "C", "A", "C", "D", "C"]
    binary_carriers = [
        {1, 3, 5}, {2, 4, 6}, {4, 6, 7, 8, 9}, {5}, {6}, {8}, {9}
    ]
    rows = tuple(
        (letter,) + tuple(int(v in carrier) for carrier in binary_carriers)
        for v, letter in enumerate(steady)
    )
    found, origins = reconstruct_genomes(parents, {v: rows[v] for v in base}, alphabets)
    assert found == rows
    assert all(origins[v] for v in range(1, len(parents)) if v != 7)
    assert all(rows[p][j] and not rows[7][j] for p, j in [(3, 1), (4, 2)])
    # p and q are contemporaneous, with each parent of p or q unary and sampled.
    times = (0, 1, 1, 2, 2, 3, 3, 3, 4, 4)
    assert all(times[p] < times[v] for v, group in enumerate(parents) for p in group)
    assert times[3] == times[4]
    assert origins[1] >= {(0, "B")} and origins[3] >= {(0, "C")}
    print("a four-state hierarchy on a network with losses from both hybrid parents matched")


def check_unordered_counterexample():
    # Here the states do not indicate accumulated events.
    networks = (
        ((), (0,), (1,), (1,), (0,)),
        ((), (0,), (1,), (0,), (1,)),
    )
    ordered_at_vertices = ["A", "B", "B", "C", "D"]
    witnesses = [None, None, 2, 3, 4]
    for parents in networks:
        origin = {state: v for v, state in enumerate(ordered_at_vertices) if v and
                  state != ordered_at_vertices[parents[v][0]]}
        assert origin == {"B": 1, "C": 3, "D": 4}
        assert all(ordered_at_vertices[p] == "A" or ordered_at_vertices[p] == "B"
                   for v, group in enumerate(parents) if v for p in group)
        assert all(v == 1 or witnesses[v] == v for v in range(1, len(parents)))
    assert networks[0] != networks[1]
    # On a fixed topology, even all sampled states leave the internal state ambiguous.
    first = ["A", "A", "B", "C", "D"]
    second = ordered_at_vertices
    assert [first[v] for v in (0, 2, 3, 4)] == [second[v] for v in (0, 2, 3, 4)]
    print("the unordered three-leaf examples preserve observations and unique state origins")


if __name__ == "__main__":
    check_binary()
    check_multistate()
    check_reticulate_hierarchy()
    check_unordered_counterexample()
