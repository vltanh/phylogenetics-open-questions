"""Single-origin tree emission mass, with a finite joint state for paired sites."""
from math import prod


def prune(parents, sampled, states, blank, birth, transition, observations):
    """birth maps possible origins to unnormalized origin-and-state masses.

    Each node follows its parent in parents, with root indexed by zero.
    The sum over all birth entries is one. Each nonroot edge transition
    is a stochastic kernel on states and keeps the all-gap state absorbing.
    A state may be a scalar for one column or a tuple for paired columns.
    """
    children = [[] for _ in parents]
    for v, u in enumerate(parents[1:], 1):
        children[u].append(v)
    indicator = dict(zip(sampled, observations, strict=True))
    conditional = [{} for _ in parents]
    nonblank = [0] * len(parents)
    for v in reversed(range(len(parents))):
        nonblank[v] = int(v in indicator and indicator[v] != blank) + sum(
            nonblank[u] for u in children[v])
        conditional[v] = {x: int(v not in indicator or indicator[v] == x) * prod(
            sum(transition[u][x].get(y, 0) * conditional[u][y] for y in states)
            for u in children[v]) for x in states}
    return sum(weight * conditional[origin][x]
               for origin, initial in birth.items() if nonblank[origin] == nonblank[0]
               for x, weight in initial.items())
