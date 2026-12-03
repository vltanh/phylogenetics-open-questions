"""Pairwise optimization and coherent-posterior landscape witnesses."""
from collections import defaultdict
from fractions import Fraction as Q


def marginals(posterior):
    """Match probabilities, and total match probability of each endpoint."""
    if sum(mass for mass, _ in posterior) != 1:
        raise ValueError("The posterior must sum to one")
    pair, left, right = defaultdict(Q), defaultdict(Q), defaultdict(Q)
    for mass, chain in posterior:
        if mass < 0 or any(not (a < c and b < d) for (a, b), (c, d) in zip(chain, chain[1:])):
            raise ValueError("Each alignment must be an increasing chain of nonnegative mass")
        for i, j in chain:
            pair[i, j] += mass
            left[i] += mass
            right[j] += mass
    return dict(pair), dict(left), dict(right)


def signed_weights(gamma, posterior):
    p, left, right = marginals(posterior)
    return {edge: 2 * value - gamma * (2 - left[edge[0]] - right[edge[1]])
            for edge, value in p.items()}


def exact_pair(positive_weights, second_length):
    """Return the highest scoring increasing chain of positive edges."""
    edges = sorted((edge, weight) for edge, weight in positive_weights.items() if weight > 0)
    pending = []
    best = [(Q(0), None)] * (second_length + 1)
    predecessor = {}

    def put(j, item):
        while j <= second_length:
            if item[0] > best[j][0]:
                best[j] = item
            j += j & -j

    def prefix(j):
        strongest = (Q(0), None)
        while j > 0:
            if best[j][0] > strongest[0]:
                strongest = best[j]
            j -= j & -j
        return strongest

    last = None
    for (i, j), weight in edges:
        if not 1 <= j <= second_length:
            raise ValueError("Positions must lie in the supplied second sequence")
        if i != last:
            for end, item in pending:
                put(end, item)
            pending.clear()
            last = i
        earlier, prior = prefix(j - 1)
        predecessor[i, j] = prior
        pending.append((j, (earlier + weight, (i, j))))
    for end, item in pending:
        put(end, item)
    value, finish = prefix(second_length)
    matches = []
    while finish is not None:
        matches.append(finish)
        finish = predecessor[finish]
    return value, tuple(reversed(matches))


def compatible(a, b):
    return a[0] != b[0] and a[1] != b[1] and (a[0] < b[0]) == (a[1] < b[1])


def greedy(gamma, posterior, ratio=False):
    p, left, right = marginals(posterior)
    gains = signed_weights(gamma, posterior)
    candidates = [edge for edge, value in gains.items() if value > 0]

    def priority(edge):
        if not ratio:
            return gains[edge]
        gaps = 2 - left[edge[0]] - right[edge[1]]
        return (gaps == 0, 2 * p[edge] / gaps if gaps else Q(0))

    chosen = []
    for edge in sorted(candidates, key=priority, reverse=True):
        if all(compatible(edge, other) for other in chosen):
            chosen.append(edge)
    return tuple(sorted(chosen))


def landscape(gamma, k, n):
    """Construct the two crossing groups from a single valid pair posterior."""
    gamma = Q(gamma)
    if k < 1 or n < 1 or gamma < 0:
        raise ValueError("Use a nonnegative gap factor and positive group sizes")
    if gamma == 0:
        guard = tuple((n + j, j) for j in range(1, k + 1))
        target = tuple((i, k + i) for i in range(1, n + 1))
        return n + k, ((Q(3, 4), guard), (Q(1, 4), target)), guard, target

    t = min(Q(1, 8), gamma / (4 * (gamma + 2)))
    eta = t / (8 * (1 + gamma))
    a = 1 - t - 2 * eta
    blocks = 1 + a * (2 + gamma) // gamma
    pad = blocks * n
    guard = tuple((k + n + j, pad + j) for j in range(1, k + 1))
    target = tuple((k + i, pad + k + i) for i in range(1, n + 1))
    posterior = []
    for d in range(blocks):
        left = tuple((k + i, d * n + i) for i in range(1, n + 1))
        right = tuple((2 * k + n + d * n + i, pad + k + i) for i in range(1, n + 1))
        posterior.append((a / blocks, left + guard + right))
    left = tuple((j, pad + j) for j in range(1, k + 1))
    right = tuple((k + n + j, pad + k + n + j) for j in range(1, k + 1))
    posterior.extend(((t, left + target + right), (eta, guard), (eta, ())))
    return 2 * k + n + pad, tuple(posterior), guard, target
