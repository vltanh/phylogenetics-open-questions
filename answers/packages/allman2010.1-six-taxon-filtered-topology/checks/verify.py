"""Check the collision by a spin expansion and the ranks by independent GM pruning."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod
from random import Random

from reconstruct import rank, reconstruct


def exact_sqrt(x):
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    assert a * a == x.numerator and b * b == x.denominator
    return Q(a, b)


def binary_joint(order, fidelity_squares):
    """Independently use the even-subset spin moments from edge-cut parities."""
    cuts = [{i} for i in order] + [set(order[:2]), set(order[3:])]
    moments = {}
    for degree in (0, 2, 4):
        for leaves in combinations(range(1, 6), degree):
            used = [w for cut, w in zip(cuts, fidelity_squares, strict=True)
                    if len(set(leaves) & cut) % 2]
            moments[leaves] = exact_sqrt(prod(used, start=Q(1)))
    joint = {}
    for spins in product((-1, 1), repeat=5):
        joint[spins] = sum(weight * prod(spins[leaf - 1] for leaf in leaves)
                           for leaves, weight in moments.items()) / 32
    assert sum(joint.values()) == 1 and min(joint.values()) > 0
    return joint


def verify_collision():
    a0 = Q(1, 2)
    first = [z * z for z in (a0, a0, Q(1, 4), Q(1, 2), Q(1, 8), Q(1, 2), Q(7, 8))]
    x, y, A, B, E, C, F = map(Q, ("943/2248", "2/7", "5261/21356", "3333/10678",
                                   "11817/42712", "33/133", "117/532"))
    assert B * F == E * C
    second = [x, x, A * C / B, y * C / F, y * F / C, A * B / (x * C), B * F / (y * A)]
    assert [str(z) for z in second] == ["943/2248", "943/2248", "5261/26866", "88/273",
                                         "39/154", "3719527/5034677", "389961/399836"]
    assert all(0 < z < 1 for z in first + second)
    p1 = binary_joint((4, 5, 3, 1, 2), first)
    p2 = binary_joint((4, 5, 2, 1, 3), second)
    weights = (347, 339, 219, 219, 381, 261, 261, 237, 237, 373)
    weight_by_pair = dict(zip(combinations(range(1, 6), 2), weights, strict=True))
    opts = ((p1, Q(3, 1024)), (p2, Q(2175, 1195936)))
    for joint, factor in opts:
        for pattern, value in joint.items():
            first_state = tuple(i + 1 for i, s in enumerate(pattern) if s == 1)
            if len(first_state) == 3:
                first_state = tuple(i for i in range(1, 6) if i not in first_state)
            if len(first_state) == 2:
                assert 32 * value == factor * weight_by_pair[first_state]
    print("Verified all 40 informative probabilities by the exact binary spin expansion.")


def random_stochastic(k, rng):
    while True:
        matrix = [[Q(rng.randrange(1, 10)) for _ in range(k)] for _ in range(k)]
        if rank(matrix) == k:
            return [[v / sum(row) for v in row] for row in matrix]


def filtered_by_pruning(n, k, parent, rng):
    root = parent.index(None)
    children = [[u for u, v in enumerate(parent) if v == node] for node in range(len(parent))]
    transition = {v: random_stochastic(k, rng) for v in range(len(parent)) if v != root}
    prior = [Q(rng.randrange(1, 10)) for _ in range(k)]
    prior = [v / sum(prior) for v in prior]

    def probability(pattern):
        def lift(v):
            if v < n:
                return [Q(s == pattern[v]) for s in range(k)]
            factors = []
            for child in children[v]:
                subtree = lift(child)
                factors.append([sum(p * q for p, q in zip(row, subtree, strict=True))
                                for row in transition[child]])
            return [prod(row) for row in zip(*factors, strict=True)]

        return sum(p * q for p, q in zip(prior, lift(root), strict=True))

    weights = {x: probability(x) for x in product(range(k), repeat=n)
               if sum(x.count(s) >= 2 for s in range(k)) >= 2}
    total = sum(weights.values())
    return {x: p / total for x, p in weights.items()}


def expected_topology(quartet, parent):
    def ancestral_path(v):
        path = {v}
        while parent[v] is not None:
            v = parent[v]
            path.add(v)
        return path

    def distance(u, v):
        return len(ancestral_path(u) ^ ancestral_path(v))

    i, j, l, m = quartet
    options = ((i, j, l, m), (i, l, j, m), (i, m, j, l))
    scores = [distance(a, b) + distance(c, d) for a, b, c, d in options]
    return None if len(set(scores)) == 1 else options[scores.index(min(scores))]


def verify_reconstruction():
    trees = (
        (6, (7, 7, 6, 8, 9, 9, None, 6, 6, 8)),  # binary caterpillar
        (6, (7, 7, 8, 8, 9, 9, None, 6, 6, 6)),  # three cherries
        (6, (7, 7, 6, 6, 6, 6, None, 6)),         # one cherry at a polytomy
        (6, (6, 6, 6, 6, 6, 6, None)),            # unresolved star
        (7, (8, 8, 7, 9, 10, 10, 7, None, 7, 7, 9)),
    )
    rng = Random(5021)
    cases = 0
    for n, parents in trees:
        for k in (2, 3):
            law = filtered_by_pruning(n, k, parents, rng)
            for result in reconstruct(n, k, law):
                assert result["resolution"] == expected_topology(result["quartet"], parents)
                cases += 3
    print(f"Verified {cases} exact population rectangle ranks against independent tree distances.")


if __name__ == "__main__":
    verify_collision()
    verify_reconstruction()
