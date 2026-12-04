"""Synthetic checks of hidden events, inversions and grid marginalization."""

from fractions import Fraction as F
from itertools import product
from math import exp, isclose, log

from solve import Placement, Transfer, birth_death_segment, inversion_generator, likelihood
from solve import marked_kernel


def integrate_two_marks(birth, death, turn, time, extinction, steps=4000):
    """Integrate the first-event equations for symmetric two-state inversion."""
    value = extinction, 1.0, 1.0, 0.0
    width = time / steps

    def slope(state):
        e, p11, same, other = state
        exit_rate = birth + death
        switch = turn + birth * e / 2
        total = -exit_rate + 2 * birth * e
        return (death - exit_rate * e + birth * e * e,
                total * p11,
                (total - switch) * same + switch * other,
                (total - switch) * other + switch * same)

    def shift(state, delta, width):
        return tuple(x + width * y for x, y in zip(state, delta, strict=True))

    for _ in range(steps):
        k1 = slope(value)
        k2 = slope(shift(value, k1, width / 2))
        k3 = slope(shift(value, k2, width / 2))
        k4 = slope(shift(value, k3, width))
        update = tuple((a + 2 * b + 2 * c + d) / 6
                       for a, b, c, d in zip(k1, k2, k3, k4, strict=True))
        value = shift(value, update, width)
    return value


def verify_branches():
    for birth, death, turn, time, end in product(
            (0, 0.4, 0.8), (0, 0.4, 0.9), (0, 0.7), (0.2, 1.7), (0, 0.3, 1)):
        e, p11, same, other = integrate_two_marks(birth, death, turn, time, end, steps=400)
        exact_e, log_p11, retain = birth_death_segment(birth, death, time, end)
        exact_p11 = exp(log_p11)
        inversion = (1 + exp(-2 * turn * time)) / 2
        condition = retain * inversion + (1 - retain) / 2
        for expected, observed in ((e, exact_e), (p11, exact_p11),
                                   (same, exact_p11 * condition),
                                   (other, exact_p11 * (1 - condition))):
            assert isclose(observed, expected, rel_tol=7e-9, abs_tol=7e-10)
    e, log_p11, retain = birth_death_segment(100, 0, 15, 0)
    assert e == 0 and log_p11 == -1500 and retain == 1

    # For a pure-birth process, conditional on N=n boundary descendants,
    # the initial mark occurs once in expectation besides n−1 background draws.
    end = F(1, 3)
    alive = F(1, 2)
    ratio = (1 - alive) * end
    scalar = sum(alive * ratio**(n - 1) * n for n in range(1, 40))
    same = sum(alive * ratio**(n - 1) * (1 + F(n - 1, 2)) for n in range(1, 40))
    other = sum(alive * ratio**(n - 1) * F(n - 1, 2) for n in range(1, 40))
    assert scalar == same + other
    _, log_p11, retain = birth_death_segment(1, 0, log(2), 1 / 3)
    assert isclose(float(scalar), exp(log_p11))
    assert isclose(float(same / scalar), (1 + retain) / 2)
    assert isclose(float(other / scalar), (1 - retain) / 2)
    assert other > 0

    states, generator = inversion_generator(3, F(1, 7))
    assert len(states) == 48
    assert len(set(states)) == len(states)
    assert all(sum(row) == 0 for row in generator)
    assert all(generator[i][j] == generator[j][i]
               for i, j in product(range(len(states)), repeat=2))
    one = states.index((1, 2, 3))
    two = states.index((1, -3, -2))
    assert generator[one][two] == F(1, 7)


def fixture():
    prior = F(1, 3), F(2, 3)
    identity = ((1, 0), (0, 1))
    transfers = {}
    placements = {
        ("root", "dup"): Placement("duplication", F(3, 4), ("stem_L", "stem_R")),
        ("root", "spec"): Placement("speciation", 1, ("side_L", "side_R")),
        ("left", "dup"): Placement("duplication", F(5, 4), ("branch_a", "branch_b")),
        ("left", "spec"): Placement("speciation", 1, ("branch_a", "branch_b")),
        **{(leaf, "tip"): Placement("leaf", 1) for leaf in "abc"},
    }
    rows = [
        ("root", "start", "dup", F(5, 6), F(2, 3)),
        ("root", "start", "spec", F(1, 2), F(5, 6)),
        ("left", "stem_L", "dup", F(2, 7), F(3, 5)),
        ("left", "side_L", "dup", F(4, 7), F(4, 5)),
        ("left", "side_L", "spec", F(1, 7), F(1, 2)),
        ("a", "branch_a", "tip", F(1, 3), F(1, 4)),
        ("b", "branch_b", "tip", F(2, 3), F(3, 7)),
        ("c", "stem_R", "tip", F(3, 5), F(1, 3)),
        ("c", "side_R", "tip", F(4, 5), F(2, 3)),
    ]
    for node, source, target, p11, retain in rows:
        transfers[node, source, target] = Transfer(p11, marked_kernel(identity, prior, retain))
    return dict(root="root", postorder=("a", "b", "c", "left", "root"), children={
        "root": ("left", "c"), "left": ("a", "b")
    }, placements=placements, transfers=transfers, start="start", stationary=prior)


def enumerate_states(data, emissions):
    nodes = ("root", "left", "a", "b", "c")
    prior = data["stationary"]
    total = F(0)
    for root_event, left_event in product(("dup", "spec"), repeat=2):
        events = ("root", root_event), ("left", left_event)
        root, left = (data["placements"][event] for event in events)
        sources = ("start", root.child_starts[0], *left.child_starts, root.child_starts[1])
        keys = list(zip(nodes, sources, (root_event, left_event, "tip", "tip", "tip")))
        if any(key not in data["transfers"] for key in keys):
            continue
        transfers = [data["transfers"][key] for key in keys]
        for old_and_new in product((0, 1), repeat=10):
            old = old_and_new[:5]
            new = old_and_new[5:]
            weight = prior[old[0]]
            for x, y, transfer in zip(old, new, transfers, strict=True):
                weight *= transfer.scalar * transfer.kernel[x][y]
            for x, (y, z), position in ((new[0], (old[1], old[4]), root),
                                        (new[1], (old[2], old[3]), left)):
                if position.event == "speciation":
                    weight *= position.weight * int(x == y == z)
                else:
                    weight *= position.weight * (int(x == y) * prior[z]
                                                 + int(x == z) * prior[y]) / 2
            for node, mark in zip(nodes[2:], new[2:], strict=True):
                weight *= emissions[node][mark]
            total += weight
    return total


def verify_grid():
    setup = fixture()
    total_by_mark = F(0)
    for marks in product((0, 1), repeat=3):
        emissions = {node: tuple(int(i == mark) for i in (0, 1))
                     for node, mark in zip("abc", marks, strict=True)}
        weighted = likelihood(**setup, emissions=emissions)
        assert weighted > 0
        assert weighted == enumerate_states(setup, emissions)
        total_by_mark += weighted
    missing = {node: (1, 1) for node in "abc"}
    marginal = likelihood(**setup, emissions=missing)
    assert marginal == total_by_mark

    one_mark_setup = dict(setup)
    one_mark_setup["stationary"] = (F(1),)
    one_mark_setup["transfers"] = {
        key: Transfer(t.scalar, ((1,),)) for key, t in setup["transfers"].items()
    }
    assert likelihood(**one_mark_setup, emissions={node: (1,) for node in "abc"}) == marginal


if __name__ == "__main__":
    verify_branches()
    verify_grid()
    print("108 marked branch ODEs, exact Yule mixture, 48 signed orders and")
    print("8 exact grid likelihoods with the unmarked marginal checked")
