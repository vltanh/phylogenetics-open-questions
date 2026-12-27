"""Exact optimization over common arc lengths, including nonzero diagonal costs."""

from fractions import Fraction as Q
from itertools import product
from math import lcm
from linked_parsimony import Network, enumerate_networks, literal_score, network_score


class Expanded(Network):
    """A switching retains every unary vertex before an inactive final edge."""

    def validate(self):
        return self._validate(allow_unary=True)


def chain_bound(q):
    if q < 1:
        raise ValueError("The state alphabet must be nonempty")
    period = lcm(*range(1, q+1))
    return q * (1 + sum(period // d - 1 for d in range(1, q+1)))


def matrices_as_rationals(matrices):
    data = tuple(tuple(tuple(map(Q, row)) for row in mat) for mat in matrices)
    if not data or not data[0]:
        raise ValueError("Expected nonempty site matrices")
    q = len(data[0])
    if not all(len(mat) == q and all(len(row) == q and min(row) >= 0
                                     for row in mat) for mat in data):
        raise ValueError("All site matrices must be nonnegative and square on the same states")
    return data


def _dominates(first, second):
    return all(a <= b for a, b in zip(first, second, strict=True))


def length_choices(matrices):
    """Return undominated candidate edge lengths for simultaneous site cost tables."""
    data = matrices_as_rationals(matrices)
    q = len(data[0])
    powers = data
    prefix = (Q(0),) * (q * len(data))
    live = {}
    for length in range(1, chain_bound(q)+1):
        signature = prefix + tuple(x for mat in powers for row in mat for x in row)
        if any(_dominates(old, signature) for old in live.values()):
            break
        live = {k: old for k, old in live.items() if not _dominates(signature, old)}
        live[length] = signature
        # The next unselected prefix ends freely after traversing this many arcs.
        prefix = tuple(min(row) for mat in powers for row in mat)
        powers = tuple(tuple(tuple(min(row[k] + cost[k][b] for k in range(q))
                                   for b in range(q)) for row in mat)
                       for mat, cost in zip(powers, data, strict=True))
    return tuple(live)


def subdivide(network, lengths):
    """Insert chains in topological order and preserve the ordering of parent choices."""
    network.validate()
    remap = {0: 0}
    parents = [()]
    chains = {}
    for v, old in enumerate(network.parents[1:], 1):
        incoming = []
        for u in old:
            length = lengths[u, v]
            if not isinstance(length, int) or length < 1:
                raise ValueError("Edge lengths must be positive integers")
            path = [remap[u]]
            for _ in range(length - 1):
                parents.append((path[-1],))
                path.append(len(parents)-1)
            incoming.append(path[-1])
            chains[u, v] = path
        remap[v] = len(parents)
        parents.append(tuple(incoming))
        for u in old:
            chains[u, v].append(remap[v])
    result = Expanded(tuple(parents), tuple(remap[v] for v in network.leaves))
    result.validate()
    return result, chains


def solve_lengths(n, r, columns, matrices, switch_penalty=0):
    """Joint search over reduced binary skeletons and bounded literal subdivisions.

    Each site matrix is used on every subarc of its site. The result includes
    labels for interior vertices even on unselected reticulation prefixes.
    The exhaustive length product can be exponential in the edge count.
    """
    data = matrices_as_rationals(matrices)
    if len(columns) != len(data) or Q(switch_penalty) < 0:
        raise ValueError("Expected one matrix per site and a nonnegative switch fee")
    q = len(data[0])
    choices = length_choices(data)
    costs = [lambda u, v, a, b, mat=mat: mat[a][b] for mat in data]
    one = ((Q(0), Q(switch_penalty)), (Q(switch_penalty), Q(0)))
    transitions = [[one] * r for _ in columns[1:]]
    best = None
    for skeleton in enumerate_networks(n, r):
        arcs = [(u, v) for v, ps in enumerate(skeleton.parents) for u in ps]
        for sizes in product(choices, repeat=len(arcs)):
            lengths = dict(zip(arcs, sizes, strict=True))
            graph, chains = subdivide(skeleton, lengths)
            incumbent = None if best is None else best["score"]
            result = network_score(graph, columns, costs, transitions, q, incumbent)
            if not result["pruned"] and (best is None or result["score"] < incumbent):
                best = dict(result, network=graph, skeleton=skeleton,
                            edge_chains=chains, lengths=lengths)
    if best is None:
        raise ValueError("No binary network satisfies the specified sizes")
    assert literal_score(best["network"], best["history"], best["assignments"],
                         costs, transitions) == best["score"]
    return best
