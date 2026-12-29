"""Check truncated pruning against enumeration and exercise the certificate."""

from fractions import Fraction as Q
from itertools import product
from math import factorial
from random import Random

from certify import (
    Fork,
    certified_best,
    edge_lower_and_message,
    order_interval,
    reversal_neighbors,
    signed_states,
    total_interval,
)


def quartet(split, terminal, internal):
    left, right = split
    return Fork(tuple((internal, Fork(tuple((terminal, t) for t in side))) for side in (left, right)))


def explicit_kernel(states, raw_neighbors, mean, cap):
    # Enumerate each ordered sequence of inversion choices before normalization.
    choices = len(raw_neighbors[0])
    s = sum(mean**k / factorial(k) for k in range(cap + 1))
    matrix = []
    for start in range(len(states)):
        row = [Q(0)] * len(states)
        for count in range(cap + 1):
            weight = mean**count / (factorial(count) * choices**count * s)
            for calls in product(range(choices), repeat=count):
                current = start
                for call in calls:
                    current = raw_neighbors[current][call]
                row[current] += weight
        assert sum(row) == 1
        matrix.append(row)
    return matrix


def star_tree_likelihood(split, observed, states, terminal, internal):
    # Enumeration averages over the root and explicitly sums each pair of child states.
    left, right = split
    bound = []
    for a, b in (left, right):
        ai, bi = states.index(observed[a]), states.index(observed[b])
        bound.append([
            sum(internal[r][x] * terminal[x][ai] * terminal[x][bi] for x in range(len(states)))
            for r in range(len(states))
        ])
    return sum(i * j for i, j in zip(*bound)) / len(states)


def binary_likelihood(split, pattern, shared_root, stay):
    def transition(a, b, p):
        return p if a == b else 1 - p

    score = Q(0)
    for root, x, y in product((0, 1), repeat=3):
        mass = Q(1, 2) * transition(root, x, shared_root) * transition(root, y, shared_root)
        for parent, clade in zip((x, y), split):
            for leaf in clade:
                mass *= transition(parent, pattern[leaf], stay)
        score += mass
    return score


def verify():
    rng = Random(2433)
    split = ("AB", "CD")
    states3 = signed_states(3)
    g = states3.index((1, -2, 3))
    assert tuple(states3[j] for j in reversal_neighbors(states3)[g]) == (
        (-1, -2, 3), (2, -1, 3), (-3, 2, -1), (1, 2, 3), (1, -3, 2), (1, -2, -3)
    )
    for n in (1, 2, 3):
        states = signed_states(n)
        neighbors = reversal_neighbors(states)
        assert all(i in neighbors[j] for i, row in enumerate(neighbors) for j in row)
        for _ in range(12):
            obs = {leaf: rng.choice(states) for leaf in "ABCD"}
            mean_t, mean_i = Q(rng.randrange(9), 10), Q(rng.randrange(9), 10)
            cap = rng.randrange(0, 4)
            tree = quartet(split, mean_t, mean_i)
            term = explicit_kernel(states, neighbors, mean_t, cap)
            interior = explicit_kernel(states, neighbors, mean_i, cap)
            expected = star_tree_likelihood(split, obs, states, term, interior)
            original = (Q(1),) * len(states)
            m_t, _ = edge_lower_and_message(mean_t, cap, neighbors, original)
            m_i, _ = edge_lower_and_message(mean_i, cap, neighbors, original)
            a = m_t**4 * m_i**2
            lo, hi = order_interval(tree, obs, states, neighbors, cap)
            assert (lo, hi) == (a * expected, 1 - a * (1 - expected))
            assert 0 <= lo <= hi <= 1
            # A tighter conditional value and confidence interval cross-checks the enclosure.
            fine_lo, fine_hi = order_interval(tree, obs, states, neighbors, cap + 5)
            assert max(lo, fine_lo) <= min(hi, fine_hi)
            assert hi - lo == 1 - a
    print("36 independent event-and-state enumeration cases passed")


def demonstrate():
    # The sequence partition consists of an independent binary substitution
    # character and a named homologous presence/absence stretch. Both favor AC.
    splits = {"AB|CD": ("AB", "CD"), "AC|BD": ("AC", "BD"), "AD|BC": ("AD", "BC")}
    observed = {"A": (1, 2), "B": (1, 2), "C": (-1, 2), "D": (-1, 2)}
    pattern = {"A": 0, "B": 1, "C": 0, "D": 1}
    states = signed_states(2)
    neighbors = reversal_neighbors(states)
    trees = {key: quartet(split, Q(1, 40), Q(1, 5)) for key, split in splits.items()}
    seq = {
        key: binary_likelihood(split, pattern, Q(7, 10), Q(3, 4))
             * binary_likelihood(split, pattern, Q(4, 5), Q(7, 10))
        for key, split in splits.items()
    }
    assert max(seq, key=seq.get) == "AC|BD"
    order = {key: order_interval(tree, observed, states, neighbors, 12) for key, tree in trees.items()}
    assert certified_best(order) == "AB|CD"
    for cutoff in range(13):
        total = {
            key: total_interval((seq[key], seq[key]), order_interval(tree, observed, states, neighbors, cutoff))
            for key, tree in trees.items()
        }
        winner = certified_best(total)
        if winner is not None:
            assert winner == "AB|CD"
            print(f"Opposed partitions: {winner} certified at cutoff {cutoff}")
            for key, (lo, hi) in total.items():
                print(f"{key} [{float(lo):.10f}, {float(hi):.10f}]")
            break
    else:
        raise AssertionError("No certificate found for the example")
    assert certified_best({"a": (Q(1, 2), Q(1, 2)), "b": (Q(1, 2), Q(1, 2))}) is None


if __name__ == "__main__":
    verify()
    demonstrate()
