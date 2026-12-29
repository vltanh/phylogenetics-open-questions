"""Finite checks of tier connectivity, exact routing, and event-profile obstruction."""

from collections import Counter, defaultdict
from functools import cache
from random import Random

from traverse import (neighbors, next_move, reticulations, reverse_walk,
                      singletons, some_completion, successors)


@cache
def cached_successors(family):
    return tuple(successors(family).items())


def completions(family):
    if len(family) == 1:
        yield (family,), 0
        return
    for option, event in cached_successors(family):
        for rest, subtotal in completions(option):
            yield (family,) + rest, event + subtotal


def by_tier(n):
    tiers = defaultdict(list)
    for chain, count in completions(singletons(n)):
        tiers[count].append(chain)
    return tiers


def count_components(chains):
    """Use the defining omitted-rank signatures, independent of routing."""
    representative = {chain: chain for chain in chains}
    at_rank = {}

    def root(node):
        while representative[node] != node:
            representative[node] = representative[representative[node]]
            node = representative[node]
        return node

    for chain in chains:
        for rank in range(1, len(chain) - 1):
            signature = (rank, chain[:rank] + chain[rank + 1:])
            prior = at_rank.setdefault(signature, chain)
            representative[root(chain)] = root(prior)
    return Counter(root(chain) for chain in chains)


def verify_reverse_walk(chains, target, count):
    printed = set()
    previous = target
    delay = 0
    for kind, current in reverse_walk(target, count):
        if kind == "output":
            assert current not in printed
            assert delay <= 3
            printed.add(current)
            delay = 0
        else:
            assert current in set(neighbors(previous))
            assert reticulations(current) == count
            previous = current
            delay += 1
    assert printed == set(chains)
    assert delay <= 1


def verify_route(source, target, count):
    seen = set()
    current = source
    while current != target:
        assert current not in seen
        seen.add(current)
        following = next_move(current, target, count)
        assert following in set(neighbors(current))
        assert reticulations(following) == count
        assert len(seen) <= 22 * len(source) * (len(source) + 1)
        current = following


def verify_profile(tiers):
    chains = tiers[1]
    fixed = [chain for chain in chains if len(chain[1]) == 3
             and dict(cached_successors(chain[0]))[chain[1]] == 0]
    assert len(fixed) == 18
    assert sorted(count_components(fixed).values()) == [3] * 6


def main():
    samples = Random(20261203)
    visited = 0
    tier_count = 0
    routes = 0
    for n in range(2, 7):
        tiers = by_tier(n)
        for count, chains in sorted(tiers.items()):
            assert len(count_components(chains)) == 1
            visited += len(chains)
            tier_count += 1
            target = some_completion(singletons(n), count)
            if n <= 4:
                verify_reverse_walk(chains, target, count)
            for source in samples.sample(chains, min(10, len(chains))):
                verify_route(source, samples.choice(chains), count)
                routes += 1
        if n == 4:
            verify_profile(tiers)
    print(f"Verified {visited} chains in {tier_count} connected tiers on 2 to 6 labels, "
          f"{routes} target routes, all reverse walks through 4 labels, and "
          "six disconnected profile-preserving components on 4 labels.")


if __name__ == "__main__":
    main()
