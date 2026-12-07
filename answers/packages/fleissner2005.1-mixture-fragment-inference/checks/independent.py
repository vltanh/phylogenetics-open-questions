"""Check finite likelihood normalization and exact-input bounds."""

from fractions import Fraction as F
from itertools import product

from mixture import Edge, capped_evidence, matchings, stationary_lengths

R = F(1, 2)
MIX = ((F(2, 5), F(1, 3)), (F(3, 5), F(0)))
IDENTITY = ((F(1), F(0)), (F(0), F(1)))


def check_pair_law():
    # The time-zero transition matches each residue to itself and
    # preserves the marginal stationary length exactly.
    identity = Edge(R, iter(MIX), 1, 0, 0)
    q = stationary_lengths(R, iter(MIX), 4)
    for n, m in product(range(5), repeat=2):
        for c in matchings(n, m):
            expected = q[n] if n == m and len(c) == n else 0
            assert identity.joint(n, m, c) == expected
    # Use an exact conditional fragment-HMM triple without computing exponentials.
    edge = Edge(R, iter(MIX), F(3, 5), F(1, 10), F(1, 2))
    for n, m in product(range(4), repeat=2):
        for c in matchings(n, m):
            assert edge.joint(n, m, c) == edge.joint(m, n, tuple((y, x) for x, y in c))


def check_cap():
    root, leaf = 0, "tip"
    identity = Edge(R, reversed(MIX), 1, 0, 0)
    parent = [(root, leaf, identity)]
    data = {leaf: 1}
    evidence = {(leaf, 0): (0,)}
    kernels = {(root, leaf): IDENTITY}
    prior = (F(1, 2), F(1, 2))
    goal = stationary_lengths(R, MIX, 1)[1] / 2
    exact = capped_evidence(root, iter(parent), data, evidence, prior, kernels, R, iter(MIX), 1)
    zero = capped_evidence(root, parent, data, evidence, prior, kernels, R, MIX, 0)
    assert exact[0] == goal
    assert zero[0] == 0 and goal <= zero[1]
    for malformed in (
        [(leaf, root, identity)],
        [(root, leaf, identity), (root, leaf, identity)],
        [(root, leaf, Edge(F(1, 3), MIX, 1, 0, 0))],
    ):
        try:
            capped_evidence(root, malformed, data, evidence, prior, kernels, R, MIX, 1)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid topology or length law accepted")
    try:
        Edge(R, MIX, F(3, 5), F(1, 10), F(1, 4))
    except ValueError:
        pass
    else:
        raise AssertionError("inconsistent fragment probabilities accepted")


if __name__ == "__main__":
    check_pair_law()
    check_cap()
    print("Independent exact identity-branch, pair reversal and cap checks passed.")
